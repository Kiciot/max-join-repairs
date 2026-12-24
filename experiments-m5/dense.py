"""Dense-margin LPs. Archive actual integer prices and check with unbounded Python integers."""
from common import *
from engine import checked_flow,save_proof
import gc, numpy as np, highspy as hs
from time import perf_counter as clock
from latin_expansion import latin,cells as latin_cells,edges,ORDERS,maps,packing
from margin_proof import pair_counts,upper_bound
from pathflow import verifies_separator

def solve_margin_lp_fast(counts, n_per_role, solver_type="ipm", time_limit=15.0):
    t0 = time.perf_counter()
    cand = list(latin_cells(counts))
    nc_cells = len(cand)
    margin_rows = {}
    for p_idx, hist in enumerate(counts):
        for pair_key, cnt in hist.items():
            margin_rows[(p_idx, pair_key)] = (len(margin_rows), float(cnt))
    n_mrows = len(margin_rows)
    role_offset = n_mrows
    n_rrows = 3 * n_per_role
    coup_offset = role_offset + n_rrows
    total_rows = coup_offset + nc_cells

    low_b = np.empty(total_rows, dtype=float)
    hi_b = np.empty(total_rows, dtype=float)
    for (p_idx, pair_key), (r_i, cnt) in margin_rows.items():
        low_b[r_i] = cnt
        hi_b[r_i] = cnt
    low_b[role_offset:coup_offset] = -np.inf
    hi_b[role_offset:coup_offset] = 1.0
    low_b[coup_offset:] = -np.inf
    hi_b[coup_offset:] = 0.0

    cand_arr = np.array(cand, dtype=np.int32)
    xs, ys, zs = cand_arr[:, 0], cand_arr[:, 1], cand_arr[:, 2]
    # Fast vectorized row index lookup!
    m0_lookup = np.zeros((n_per_role, n_per_role), dtype=np.int32)
    m1_lookup = np.zeros((n_per_role, n_per_role), dtype=np.int32)
    m2_lookup = np.zeros((n_per_role, n_per_role), dtype=np.int32)
    for (p_idx, (a, b)), (r_i, _) in margin_rows.items():
        if p_idx == 0: m0_lookup[a, b] = r_i
        elif p_idx == 1: m1_lookup[a, b] = r_i
        else: m2_lookup[a, b] = r_i

    total_cols = 2 * nc_cells
    starts = np.arange(0, 4 * total_cols + 1, 4, dtype=np.int32)
    row_idx = np.empty(4 * total_cols, dtype=np.int32)
    vals = np.ones(4 * total_cols, dtype=float)

    h_base = np.arange(nc_cells) * 4
    row_idx[h_base] = m0_lookup[xs, ys]
    row_idx[h_base + 1] = m1_lookup[xs, zs]
    row_idx[h_base + 2] = m2_lookup[ys, zs]
    row_idx[h_base + 3] = coup_offset + np.arange(nc_cells, dtype=np.int32)
    vals[h_base + 3] = -1.0

    w_base = (nc_cells + np.arange(nc_cells)) * 4
    row_idx[w_base] = role_offset + xs
    row_idx[w_base + 1] = role_offset + n_per_role + ys
    row_idx[w_base + 2] = role_offset + 2 * n_per_role + zs
    row_idx[w_base + 3] = coup_offset + np.arange(nc_cells, dtype=np.int32)

    obj = np.zeros(total_cols, dtype=float)
    minimize=solver_type=="ipm_min"
    obj[nc_cells:] = -1.0 if minimize else 1.0
    model = hs.Highs()
    model.setOptionValue("output_flag", False)
    model.setOptionValue("threads", 1)
    model.setOptionValue("time_limit", time_limit)
    model.setOptionValue("solver", "ipm" if minimize else solver_type)
    if solver_type in ("ipm","ipm_min"):
        model.setOptionValue("run_crossover", "off")
        model.setOptionValue("ipm_optimality_tolerance", 1e-9)
    model.addRows(total_rows, low_b, hi_b, 0, np.zeros(total_rows + 1, dtype=np.int32),
                  np.array([], dtype=np.int32), np.array([], dtype=float))
    model.addCols(total_cols, obj, np.zeros(total_cols), np.ones(total_cols), len(vals), starts, row_idx, vals)
    if minimize:model.setMinimize()
    else:model.setMaximize()
    t_build = time.perf_counter() - t0
    t1 = time.perf_counter()
    model.run()
    t_solve = time.perf_counter() - t1
    st = model.modelStatusToString(model.getModelStatus())
    sol = model.getSolution()
    end=clock()
    proof=None
    ub=None
    info=model.getInfo()
    signed_bounds={}
    chosen=None
    if sol.dual_valid:
        scale=10**6
        prices=sol.row_dual
        for sign in ((-1,1) if minimize else (1,-1)):
            candidate={'denominator':scale,'margins':[],'roles':[]}
            for (j,(x,y)),(i,_) in margin_rows.items():
                a=round(sign*prices[i]*scale)
                if a:candidate['margins'].append([j,x,y,a])
            for k,p in enumerate(prices[role_offset:coup_offset]):
                if (b:=round(sign*p*scale))>0:candidate['roles'].append([k//n_per_role,k%n_per_role,b])
            bound=upper_bound(counts,candidate)
            signed_bounds[str(sign)]=bound
            if ub is None or bound<ub:
                ub,chosen,proof=bound,sign,candidate
    def finite(x):return x if np.isfinite(x) else None
    raw=model.getObjectiveValue() if sol.value_valid else None
    return dict(status=st,build_s=t_build,solve_s=t_solve,check_s=clock()-end,
                cells=nc_cells,dual_ub=ub,dual_valid=sol.dual_valid,signed_bounds=signed_bounds,chosen_sign=chosen,
                objective=(-raw if minimize else raw) if raw is not None else None,raw_objective=raw,
                primal_status=info.primal_solution_status,dual_status=info.dual_solution_status,
                max_primal_infeasibility=finite(info.max_primal_infeasibility),
                max_dual_infeasibility=finite(info.max_dual_infeasibility),
                ipm_steps=info.ipm_iteration_count,simplex_steps=info.simplex_iteration_count),proof

def counts_for(case,n):
    if case=='latin':
        lo,hi,c=latin(n)
        a,b=maps(n)
        packing(lo,a,n-1)
        packing(hi,b,n)
        return c,n
    zero={(x,y,z) for x in range(n) for y in range(n) for z in range(n) if x==0 or y==0 or z==0}
    packing(zero,[(0,1,2),(2,0,1),(1,2,0)],3)
    return [dict(sorted(t.items())) for t in pair_counts(zero)],3

def cuts(n,counts):
    start=clock()
    records=[]
    for order in ORDERS:
        links=edges(counts,order)
        arrays=[tuple(np.array(sorted(pair),dtype=np.int32).T) for pair in links]
        k,p,c=checked_flow([n]*3,arrays)
        records.append((links,k,p,c))
    elapsed=clock()-start
    for links,k,p,c in records:
        assert k==n==len(set(c)) and verifies_separator(links,c)
        assert all(len(set(t))==n for t in p.T)
        assert all((x,y) in links[0] and (y,z) in links[1] for x,y,z in p.tolist())
    return elapsed,clock()-start-elapsed,[v[3] for v in records]

if __name__=='__main__':
    for case,sizes in [('latin',[16,32,64,128]),('planes',[32,64])]:
        for n in sizes:
            counts,target=counts_for(case,n)
            if case=='latin':
                for trial in range(6):
                    dt,ct,cert=cuts(n,counts)
                    emit('dense',case=case,n=n,method='cuts',trial=trial,elapsed_s=dt,check_s=ct,
                         status='Certified',dual_ub=min(map(len,cert)),cuts=cert,cells=n**3)
            if n>64:continue
            for solver,limit in [('ipm',30),('ipm_min',30),('simplex',15)]:
                print(now(),case,n,solver,flush=True)
                for trial in range(6):
                    gc.collect()
                    rec,cert=solve_margin_lp_fast(counts,n,solver,limit)
                    if cert is not None:
                        fn=f'dual-{case}-{n}-{solver}-{trial}.json.gz'
                        rec.update(certificate=fn,certificate_sha256=save_proof(fn,cert))
                    emit('dense',case=case,n=n,method=solver,trial=trial,limit_s=limit,**rec)
                    assert rec['cells']==n**3
                    if rec['status']=='Optimal':
                        assert rec['dual_ub']==target and abs(rec['objective']-target)<1e-4,rec
                    else:
                        assert rec['status'] in ('Time limit reached','Unknown'),rec
                        if trial==0:break
