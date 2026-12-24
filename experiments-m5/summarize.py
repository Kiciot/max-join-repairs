"""Recalculate all reportable aggregates directly from trial or phase logs."""
from common import *
from statistics import median
from collections import defaultdict
from itertools import product

LEIPZIG=('bib-mapped','bib-prefix3','bib-prefix2')
SCALE=('scale-1000-8','scale-10000-8','scale-20000-16','scale-50000-16','scale-100000-16')
REAL=('year','census')
WIDTHS=(2,4,8,16,24,32)
DENSE=(('latin',16),('latin',32),('latin',64),('planes',32),('planes',64))
JOINT=tuple(f'{n}-{d}-{s}' for n,d,s in product((24,32),(4,6),range(5)))

def read(name):
    return json.loads((OUT/(name+'.json')).read_bytes())

def rows(name):
    return [json.loads(x) for x in (OUT/(name+'.jsonl')).read_text().splitlines()]

def grouped(name,*fields):
    groups=defaultdict(list)
    for r in rows(name):
        groups[tuple(r[k] for k in fields)].append(r)
    return dict(groups)

def ms(series,key):
    return 1000*median(x[key] for x in series)

def trials(series,complete):
    assert [x['trial'] for x in series]==list(range(6 if complete else 1)), series[0]
    return series[1:]

def const(data,key):
    values={x[key] for x in data}
    assert len(values)==1,(key,values)
    return values.pop()

def medians(series):
    return {k[:-2]+'_ms':ms(series,k) for k in series[0] if k.endswith('_s')}

def baseline():
    out={}
    g=grouped('baseline','case','method')
    plan=read('baseline_plan')
    assert len(g)==25 and set(g)==set(map(tuple,plan['jobs']))
    assert digest(ROOT/'baseline.py')==plan['code']
    for (case,method),series in g.items():
        ok=all(x['result']=='ok' for x in series)
        assert all(x['result'] in ('ok','timeout') for x in series)
        ss=trials(series,series[0]['result']=='ok')
        r=dict(status='ok' if ok else 'timeout',runs=len(ss))
        if ok:
            r['elapsed_ms']=ms(ss,'elapsed_s')
            r['value']=const(series,'expected')
            r['solver_ms']=1000*median(x['details']['opt_s'] for x in ss)
        else:
            r['timeouts']=[dict(trial=t['trial'],wall_s=t['elapsed_s'],reason=t['solver_status'])
                           for t in series if t['result']=='timeout']
        out.setdefault(case,{})[method]=r
    return out

def flow():
    result={}
    for name,workloads,methods in [('simple',LEIPZIG+SCALE,['cpp','sql_cpp','python']),
                                  ('real',REAL,['sql_cpp','python'])]:
        g=grouped(name,'case','method')
        assert set(g)==set(product(workloads,methods))
        for workload in workloads:
            allruns=[x for method in methods for x in g[workload,method]]
            assert all(x['verified'] for x in allruns)
            r={key:const(allruns,key) for key in ('facts','witnesses','optimum')}
            for method in methods:r[method]=medians(trials(g[workload,method],True))
            r['python_over_sql_cpp']=r['python']['elapsed_ms']/r['sql_cpp']['elapsed_ms']
            result[workload]=r
    return result

def stress():
    g=grouped('stress','k','method')
    assert set(g)==set(product(WIDTHS,('reuse','stream','sql')))
    data={}
    for (k,m),series in g.items():
        assert all(x['verified'] and x['supports']==288 and x['bindings']==288*k**3 and x['optimum']==72 for x in series)
        data.setdefault(str(k),dict(bindings=288*k**3))[m]=medians(trials(series,True))
    return data

def joint():
    data={}
    g=grouped('joint','case','method')
    assert set(g)==set(product(JOINT,['rectangle','greedy','mip']))
    for (case,m),series in g.items():
        assert [x['budget'] for x in series]==([256] if m=='rectangle' or series[0]['certified'] else [256,2048])
    for method in ('rectangle','greedy','mip'):
        first=[g[c,method][0] for c in JOINT]
        good=[r for r in first if r['certified']]
        retry=[t for c in JOINT for t in g[c,method][1:]]
        item=dict(attempts=len(first),certified=len(good),elapsed_ms=ms(first,'elapsed_s'),
                  gzip_bytes=median(r['gzip_bytes'] for r in good) if good else None,
                  retries=[{k:r[k] for k in ('case','nodes','certified','elapsed_s')} for r in retry],
                  certified_after_retries=len(good)+sum(r['certified'] for r in retry))
        if method!='rectangle':
            item.update(seed_ms=ms(first,'seed_s'),check_ms=ms(good,'check_s') if good else None)
        data[method]=item
    return data

def dense():
    g=grouped('dense','case','n','method')
    assert set(g)=={(a,n,m) for a,n in DENSE for m in ('ipm','ipm_min','simplex')}|{('latin',n,'cuts') for n in [16,32,64,128]}
    data={}
    for (case,n,m),series in g.items():
        assert all(t['cells']==n**3 for t in series)
        ss=trials(series,series[0]['status'] in ('Optimal','Certified'))
        r=dict(cells=n**3,runs=len(ss))
        if all(t['status'] in ('Optimal','Certified') for t in series):
            r.update(status='ok',bound=const(series,'dual_ub'),**medians(ss))
            if m!='cuts':r['model_and_solve_ms']=1000*median(x['build_s']+x['solve_s'] for x in ss)
        else:
            nonoptimal=[x for x in series if x['status'] not in ('Optimal','Certified')]
            assert all(x['status'] in ('Unknown','Time limit reached') for x in nonoptimal)
            r.update(status='unknown' if any(x['status']=='Unknown' for x in nonoptimal) else 'timeout',
                     failed_trials=[{k:x[k] for k in ('trial','solve_s','status','dual_ub')} for x in nonoptimal])
        data.setdefault(f'{case}-{n}',{})[m]=r
    return data

def publications():
    phases=read('phases')
    assert phases['repeats']==9 and set(phases['cases'])==set(LEIPZIG)
    release=read('release')
    assert release['runs']==5 and len(release['weekly'])==4 and set(release['leipzig'])==set(LEIPZIG)
    cost={}
    py={}
    for case in LEIPZIG:
        s=phases['cases'][case]
        assert len(s['samples_ns'])==9
        py[case]={k:median(x[k] for x in s['samples_ns'])/1e6 for k in s['samples_ns'][0]}
        assert py[case]==s['median_ms']
        r=release['leipzig'][case]
        assert len(r['view_build_seconds'])==len(r['view_check_seconds'])==5
        cost[case]=dict(build_ms=1000*median(r['view_build_seconds']),check_ms=1000*median(r['view_check_seconds']),
                        gzip_bytes=r['view_certificate_gzip_bytes'],**r['guarantees'])
    weeks=read('bare-summary-stats')['repetitions']
    assert len(weeks)==3 and all(t['replay']['complete'] for t in weeks)
    assert all(t['replay']['counts']==weeks[0]['replay']['counts'] for t in weeks)
    weekly={k:median(x[k] for x in weeks) for k in ['generation_process_s','replay_process_s','end_to_end_s','proof_bytes']}
    weekly.update(generation_s=median(x['worker_s']['generation'] for x in weeks),
                  verification_s=median(x['replay']['phases']['proof_verification'] for x in weeks),
                  counts=weeks[0]['replay']['counts'])
    return dict(release=cost,phase_ms=py,weekly=weekly)

def aggregate():
    return dict(host=read('host'),baseline=baseline(),flow=flow(),stress=stress(),joint=joint(),
                dense=dense(),guarded_screens=rows('cutoff_confirmation'),**publications())

if __name__=='__main__':
    save('results.json',aggregate())
    print('Recomputed',OUT/'results.json')
