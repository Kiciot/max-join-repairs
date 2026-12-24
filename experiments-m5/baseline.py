"""Time single-thread LP/MIP and MaxSAT baselines on decoded relations."""
from common import *
from collections import defaultdict
from itertools import combinations
from statistics import median
import signal,gc,math,traceback
import highspy as hs
import numpy as np
from pysat.formula import WCNF
from pysat.solvers import Solver
from pysat.examples.rc2 import RC2
from prepare import load_case, scale
from maxsat_baseline import relations,Encoding
from compiler import join,relation
# Use the archived formulations, starting the limit before matrix construction.
import highs_models
from repair_mip import generic
def clique_repair_mip(schema, tables, seconds=60.0):
    t0 = time.perf_counter()
    from compiler import join, relation
    options = defaultdict(list)
    for name, rows in tables.items():
        for row in sorted(rows):
            options[name, row[0]].append((name, row))
    limits, selection, fact_row_key = {}, {}, {}
    for block, facts in options.items():
        if len(facts) > 1:
            bkey = ('block', block)
            limits[bkey] = (1, 1)
            for f in facts:
                fkey = ('fact_cap', f)
                limits[fkey] = (-float('inf'), 0)
                selection[f] = [(bkey, 1), (fkey, -1)]
                fact_row_key[f] = fkey
        else:
            f = facts[0]
            fkey = ('single_cap', f)
            limits[fkey] = (0, 1)
            fact_row_key[f] = fkey
    columns = []
    witnesses = 0
    for assignment in join([relation(scope, tables[r]) for r, scope in schema.items()]):
        entries = [(fact_row_key[(name, tuple(assignment[v] for v in scope))], 1)
                   for name, scope in schema.items()]
        columns.append((1, entries))
        witnesses += 1
    columns.extend((0, entries) for entries in selection.values())
    t_build = time.perf_counter() - t0
    res = highs_models.optimize(columns, limits, integer=True, seconds=max(0.1, seconds - t_build))
    return dict(res, build_s=t_build, total_s=time.perf_counter() - t0, witnesses=witnesses)

def build_reduced_wcnf(enc):
    single = {b[0] for b in enc.blocks.values() if len(b) == 1}
    relevant = {v for w in enc.witnesses for v in w if v not in single}
    renumber = {}
    formula = WCNF()
    for block in enc.blocks.values():
        if relevant.isdisjoint(block):
            continue
        local = []
        for fact in block:
            renumber[fact] = len(renumber) + 1
            local.append(renumber[fact])
        formula.append(local)
        for a, b in combinations(local, 2):
            formula.append([-a, -b])
    for witness in enc.witnesses:
        prefix = []
        for fact in witness:
            if fact in single:
                continue
            lit = renumber[fact]
            formula.append(prefix + [lit], weight=1)
            prefix.append(-lit)
    return formula

def run_rc2_with_timeout(formula, total_witnesses, cap_s=60.0):
    t0 = time.perf_counter()
    state = {"cost_lb": 0}
    class TimedRC2(RC2):
        def process_core(self):
            if time.perf_counter() - t0 >= cap_s:
                raise TimeoutError()
            super().process_core()
            state["cost_lb"] = self.cost

    def handler(signum, frame):
        raise TimeoutError()

    old_h = signal.signal(signal.SIGALRM, handler)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, cap_s-(time.perf_counter()-t0)))
    try:
        with TimedRC2(formula, solver='g3') as solver:
            model = solver.compute()
            cost = solver.cost
        signal.setitimer(signal.ITIMER_REAL, 0)
        return dict(status="Optimal", total_s=time.perf_counter() - t0,
                    value=total_witnesses - cost, dual_ub=total_witnesses - cost)
    except TimeoutError:
        signal.setitimer(signal.ITIMER_REAL, 0)
        return dict(status="Timeout", total_s=cap_s, value=None,
                    dual_ub=total_witnesses - state["cost_lb"], cost_lb=state["cost_lb"])
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_h)

def run_ihs_with_timeout(wcnf, total_witnesses, cap_s=60.0):
    """Implicit Hitting Set (MaxHS-style SAT+HiGHS) solver with hard POSIX wall-clock timer."""
    t0 = time.perf_counter()
    hard = list(wcnf.hard)
    soft = list(wcnf.soft)
    weights = list(wcnf.wght)
    m = len(soft)
    top_var = wcnf.nv
    relax_vars = [top_var + 1 + i for i in range(m)]
    aug = list(hard) + [list(cl) + [rv] for cl, rv in zip(soft, relax_vars)]
    rv_to_idx = {rv: i for i, rv in enumerate(relax_vars)}

    mip = hs.Highs()
    mip.setOptionValue("output_flag", False)
    mip.setOptionValue("threads", 1)
    mip.addCols(m, np.array(weights, dtype=float), np.zeros(m), np.ones(m),
                0, np.zeros(m+1, dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=float))
    mip.changeColsIntegrality(m, np.arange(m, dtype=np.int32), np.ones(m, dtype=np.uint8))
    mip.setMinimize()

    mip.setOptionValue("mip_rel_gap", 0.0)
    mip.setOptionValue("mip_abs_gap", 0.0)
    state = {"lb": 0, "ub": sum(weights), "cores": 0}

    def handler(signum, frame):
        raise TimeoutError()

    old_h = signal.signal(signal.SIGALRM, handler)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, cap_s-(time.perf_counter()-t0)))
    try:
        with Solver(name="g3", bootstrap_with=aug) as sat:
            if sat.solve(assumptions=[]):
                mod = set(sat.get_model())
                state["ub"] = min(state["ub"], sum(weights[i] for i, cl in enumerate(soft) if not any(lit in mod for lit in cl)))
            hs_set = set()
            first_iter = True
            while time.perf_counter() - t0 < cap_s:
                if not first_iter:
                    rem = cap_s - (time.perf_counter() - t0)
                    if rem <= 0.05:
                        raise TimeoutError()
                    mip.setOptionValue("time_limit", rem)
                    mip.run()
                    st = mip.modelStatusToString(mip.getModelStatus())
                    sol = mip.getSolution()
                    if not sol.value_valid:
                        raise TimeoutError()
                    info = mip.getInfo()
                    if info.mip_dual_bound is not None and math.isfinite(info.mip_dual_bound):
                        state["lb"] = max(state["lb"], int(round(info.mip_dual_bound)))
                    hs_set = {i for i, val in enumerate(sol.col_value) if val > 0.5}
                    if state["lb"] >= state["ub"]:
                        signal.setitimer(signal.ITIMER_REAL, 0)
                        return dict(status="Optimal", total_s=time.perf_counter()-t0,
                                    value=total_witnesses-state["ub"], dual_ub=total_witnesses-state["ub"], cores=state["cores"])
                else:
                    st = "Optimal"
                    first_iter = False

                blocked = set(hs_set)
                new_cores = []
                while time.perf_counter() - t0 < cap_s:
                    assumps = [-relax_vars[i] for i in range(m) if i not in blocked]
                    ok = sat.solve(assumptions=assumps)
                    if ok:
                        mod = set(sat.get_model())
                        cost = sum(weights[i] for i, cl in enumerate(soft) if not any(lit in mod for lit in cl))
                        if cost < state["ub"]:
                            state["ub"] = cost
                        break
                    core = sat.get_core()
                    if not core:
                        raise RuntimeError("Inconsistent hard clauses")
                    c_idx = sorted(rv_to_idx[-lit] for lit in core)
                    new_cores.append(c_idx)
                    blocked.update(c_idx)
                    if len(new_cores) >= 64:
                        break
                if not new_cores:
                    if time.perf_counter()-t0 >= cap_s: raise TimeoutError()
                    if st == "Optimal":
                        signal.setitimer(signal.ITIMER_REAL, 0)
                        return dict(status="Optimal", total_s=time.perf_counter()-t0,
                                    value=total_witnesses-state["ub"], dual_ub=total_witnesses-state["ub"], cores=state["cores"])
                    break
                if state["lb"] >= state["ub"]:
                    signal.setitimer(signal.ITIMER_REAL, 0)
                    return dict(status="Optimal", total_s=time.perf_counter()-t0,
                                value=total_witnesses-state["ub"], dual_ub=total_witnesses-state["ub"], cores=state["cores"])
                r_lo = np.ones(len(new_cores), dtype=float)
                r_hi = np.full(len(new_cores), np.inf, dtype=float)
                starts, cols_flat, vals_flat = [0], [], []
                for c_idx in new_cores:
                    cols_flat.extend(c_idx)
                    vals_flat.extend([1.0]*len(c_idx))
                    starts.append(len(cols_flat))
                mip.addRows(len(new_cores), r_lo, r_hi, len(cols_flat),
                            np.array(starts, dtype=np.int32), np.array(cols_flat, dtype=np.int32), np.array(vals_flat, dtype=float))
                state["cores"] += len(new_cores)
        raise TimeoutError()
    except TimeoutError:
        signal.setitimer(signal.ITIMER_REAL, 0)
        return dict(status="Timeout", total_s=cap_s, value=total_witnesses-state["ub"],
                    dual_ub=total_witnesses-state["lb"], cores=state["cores"])
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_h)

# The optimizer constructs the matrix before calling Highs.run. Give it only
# the remaining time. Detect native overruns and keep actual elapsed times.
import inspect
src=inspect.getsource(highs_models.optimize)
assert src.count('    model.run()')==1
src=src.replace('    model.run()', '''    left=deadline-start
    if left<=0: raise TimeoutError()
    assert model.setOptionValue("time_limit",left)==hs.HighsStatus.kOk
    model.run()
    ''')
exec(compile(src,'<archived optimizer with residual budget>','exec'),vars(highs_models))
import repair_mip
repair_mip.optimize=highs_models.optimize
def job(case,method):
    if case.startswith('scale-'):
        _,ns,ds=case.split('-')
        n,d=int(ns),int(ds)
        ab,bc=scale(n,d)
        target=3*(n//2)//4+n-n//2
        wc=n*d*d
    else:
        joint=case=='tags-tag'
        dataset=load_case(ART/'instances'/(case+'.json.gz'))
        ab,bc,tr=dataset
        schema,tables=relations(dataset,joint)
        wc=len(Encoding(dataset,joint).witnesses)
        target={'bib-mapped':2153,'bib-prefix3':2168,'bib-prefix2':2188,'tags-tag':53}[case]
    def run():
        tic=time.perf_counter()
        highs_models.deadline=tic+60
        if method in ('rc2','raw_rc2','ihs'):
            enc=Encoding(dataset,joint)
            if method=='raw_rc2':
                w=WCNF()
                for clause in enc.hard():w.append(clause)
                for clause in enc.soft():w.append(clause,weight=1)
            else: w=build_reduced_wcnf(enc)
            b=time.perf_counter()-tic
            if b>=60: raise TimeoutError()
            ans=(run_ihs_with_timeout if method=='ihs' else run_rc2_with_timeout)(w,wc,60-b)
            ans.pop('total_s',None)
            ans['build_s']=b
            ans['opt_s']=time.perf_counter()-tic-b
        elif method=='clique':ans=clique_repair_mip(schema,tables)
        elif method=='witness':ans=generic(schema,tables,seconds=60)
        elif method=='edge':ans=highs_models.compact(ab,bc,60)
        elif method=='path':ans=highs_models.expanded(ab,bc,60)
        else:raise ValueError(method)
        elapsed=time.perf_counter()-tic
        status=ans.pop('status')
        result='ok' if status=='Optimal' and elapsed<=60 else 'timeout' if status in ('Time limit reached','Timeout') or elapsed>60 else 'failure'
        if status=='Optimal':
            assert ans['value'] is not None and abs(ans['value']-target)<1e-5,ans
        if method in ('clique','witness','rc2','raw_rc2','ihs'):
            ub=ans.get('dual_ub',ans.get('dual'))
            if ub is not None: assert target<=ub+1e-4,(case,method,target,ans)
            if ans.get('value') is not None: assert ans['value']<=target+1e-4
        return dict(result=result,solver_status=status,elapsed_s=elapsed,expected=target,join_size=wc,details=ans)
    print(now(),case,method,flush=True)
    for i in range(6):
        gc.collect()
        begin=time.perf_counter()
        try: entry=run()
        except TimeoutError:entry=dict(result='timeout',solver_status='Build timeout',elapsed_s=time.perf_counter()-begin)
        emit('baseline',case=case,method=method,trial=i,**entry)
        print(' ',i,entry['result'],round(entry['elapsed_s'],5),flush=True)
        if not i and entry['result']!='ok':break

def schedule():
    for case in ('bib-mapped','bib-prefix3','bib-prefix2'):
        for method in ('clique','edge','path','witness','rc2','ihs'):
            yield case,method
        if case=='bib-mapped':yield case,'raw_rc2'
    yield 'tags-tag','clique'
    for n,d in ((1000,8),(10000,8),(20000,16),(50000,16),(100000,16)):
        yield f'scale-{n}-{d}','edge'
if __name__=='__main__':
    save('baseline_plan.json',dict(code=digest(Path(__file__)),jobs=list(schedule())))
    failed=[]
    for case,method in schedule():
        try:job(case,method)
        except Exception:
            failed.append((case,method))
            emit('failures',case=case,method=method,trace=traceback.format_exc())
            traceback.print_exc()
        gc.collect()
    print(now(),'finished, failed:',failed)
    if failed:sys.exit(1)
