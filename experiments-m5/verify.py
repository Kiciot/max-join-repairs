"""Read the fresh trial logs and replay serialized evidence. No optimizer is run."""
from common import *
from summarize import aggregate,read,rows,grouped,LEIPZIG,SCALE,REAL,WIDTHS,JOINT
from collections import Counter
from itertools import product
import gc,gzip,sqlite3
import numpy as np
import leipzig_release as lr
from prepare import scale
from pathflow import verifies_separator,projected,directed_blocks,make_repair
from compiler import check
from census import SCHEMA,facts
from correlation import check_joint
import packing_proofs as pp
from latin_expansion import latin,edges,ORDERS,maps,packing
from margin_proof import upper_bound,pair_counts
import summary_generation as sg
sys.path.insert(0,str(SUP/'checks'/'support_stress'))
import support_stress as ss

def loadz(p):
    with gzip.open(p,'rt') as f:return json.load(f)

def proof(r):
    name=r['certificate']
    assert Path(name).name==name and digest(OUT/name)==r['certificate_sha256']
    return OUT/name

def samples(src,fields):
    for key,series in grouped(src,*fields).items():
        chosen=[r for r in series if 'certificate' in r]
        assert len(chosen)==1 and chosen[0]['trial']==1
        yield key,chosen[0],proof(chosen[0])

def reference(script):
    return subprocess.check_output([sys.executable,'-B','-S',str(ART/script)],cwd=ART,text=True).strip()

def simple(summary):
    # Check against the original sets and key domains, independent of numpy scatter in generation.
    certs={k:(r,path) for k,r,path in samples('simple',('case','method'))}
    report={}
    for case in LEIPZIG+SCALE:
        if case in LEIPZIG:
            ab,bc=lr.inputs(case)
            released,active=lr.interface(ab,bc)
            lu=summary['release'][case]
            set_active=set(active)
            report[case]=dict(active=len(active),outer=len(released),
                              left=sum(y in set_active for x,y in ab),
                              right=sum(y in set_active for y,z in bc),
                              interval=[lu['split_min'],lu['split_max']])
            assert summary['flow'][case]['optimum']==read('phases')['cases'][case]['count']
        else:
            _,n,d=case.split('-')
            ab,bc=scale(int(n),int(d))
        keys=[{x for x,y in ab},{z for y,z in bc},{y for x,y in ab},{y for y,z in bc}]
        left=Counter(y for x,y in ab)
        right=Counter(y for y,z in bc)
        wc=sum(count*right[y] for y,count in left.items())
        for method in ('sql_cpp','cpp','python'):
            r,file=certs[case,method]
            assert wc==r['witnesses'] and r['facts']==2*(len(ab)+len(bc))
            with np.load(file,allow_pickle=False) as f:
                assert set(f.files)=={'rx','sz','ry','sy','cut'}
                rx,sz,ry,sy=[f[k].tolist() for k in ('rx','sz','ry','sy')]
                cut=list(map(tuple,f['cut'].tolist()))
            for a,domain in zip((rx,sz,ry,sy),keys):
                assert {i for i,v in enumerate(a) if v!=-1}==domain
            assert all((x,rx[x]) in ab for x in keys[0]) and all((sz[z],z) in bc for z in keys[1])
            assert all((ry[y],y) in ab for y in keys[2]) and all((y,sy[y]) in bc for y in keys[3])
            k=sum(rx[ry[y]]==y==sz[sy[y]] for y in keys[2]&keys[3])
            assert k==len(cut)==len(set(cut))==r['optimum'] and verifies_separator([ab,bc],cut)
        del ab,bc,keys
        gc.collect()
        print('Replayed',case,flush=True)
    return report

def year_data():
    tables={k:set(map(tuple,v)) for k,v in loadz(ART/'year-input.json.gz').items()}
    tables.update(b={(y,x) for x,y in tables['a']},d={(z,y) for y,z in tables['c']})
    schema=dict(a='xy',b='yx',c='yz',d='zy',p='xu',q='yu',s='yv',t='zv')
    with sqlite3.connect(':memory:') as db:
        for table,scope in schema.items():
            db.execute(f'CREATE TABLE {table} ({scope[0]},{scope[1]})')
            db.executemany(f'INSERT INTO {table} VALUES (?,?)',tables[table])
        sql='SELECT COUNT(*) FROM '+' NATURAL JOIN '.join(schema)
        full=db.execute(sql).fetchone()[0]
        original=sum(map(len,tables.values()))
        db.execute('DELETE FROM p WHERE x NOT IN (SELECT x FROM a)')
        tables['p']=set(db.execute('SELECT x,u FROM p'))
        trimmed=db.execute(sql).fetchone()[0]
        assert trimmed==full
    return schema,tables,dict(original_facts=original,timed_facts=sum(map(len,tables.values())),
                               original_witnesses=full,witnesses=trimmed)

def real():
    report={}
    for (case,method),r,path in samples('real',('case','method')):
        if case=='year':
            schema,data,sizes=year_data()
            assert sizes['timed_facts']==r['facts'] and sizes['witnesses']==r['witnesses']
            report['year_sqlite']=sizes
        else:
            schema,data=SCHEMA,facts(loadz(ART/'census-input.json.gz'))
        assert sum(map(len,data.values()))==r['facts']
        obj=loadz(path)
        assert obj['case']==case and obj['optimum']==r['optimum']
        rep={k:{v[0]:tuple(v) for v in rel} for k,rel in obj['repair'].items()}
        assert all(len(rep[k])==len(v) for k,v in obj['repair'].items())
        assert check(schema,data,rep,obj['cuts'],r['optimum'])
        del obj,rep,data
        gc.collect()
        print('Replayed',case,method,flush=True)
    report['census_reference']=reference('census.py')
    report['census_thresholds']=json.loads(reference('census_threshold.py'))
    report['census_metrics']=json.loads((ART/'results/census.json').read_bytes())['independent']
    a=report['census_metrics']
    for r in rows('real'):
        if r['case']=='census':
            assert r['optimum']==a['direct_optimum'] and r['witnesses']==a['eligible_middle_pairs']
    return report

def stress():
    certs={k:(r,path) for k,r,path in samples('stress',('k','method'))}
    for k in WIDTHS:
        data,xy,yz=ss.make_instance(96,k,20261129)
        for method in ('reuse','stream','sql'):
            r,file=certs[k,method]
            obj=loadz(file)
            values={tuple(v[:2]):tuple(v) for v in obj['preimages']}
            assert len(values)==len(obj['preimages'])==r['supports']
            ss.validate_preimages(data,values,xy)
            paths=obj['paths']
            assert len(paths)==r['optimum'] and all((x,y) in xy and (y,z) in yz for x,y,z in paths)
            assert all(len(set(col))==len(paths) for col in zip(*paths))
            rep=ss.make_repair(data,values,paths)
            ss.check_repair_and_cut(data,rep,96,r['optimum'])
    return len(certs)

def joint():
    seen=Counter()
    count=0
    for r in rows('joint'):
        case=r['case']
        if not r['certified']:
            assert 'certificate' not in r
            if r['method']!='rectangle':assert r['nodes']==r['budget']
            continue
        n,d,s=map(int,case.split('-'))
        data=pp.sampled(n,d,7000003+1000*n+50*d+s)
        file=proof(r)
        assert file.stat().st_size==r['gzip_bytes']
        obj=loadz(file)
        if r['method']=='rectangle':
            pack=pp.packing(data,obj['packing'])
            rs=set(data)
            a,b=projected(rs)
            assert check_joint(rs,make_repair(directed_blocks(a,b,rs),pack),obj['tree'])
            value=len(pack)
        else:value=pp.verify(data,obj)
        assert value==r['optimum']
        if case in seen:assert seen[case]==value
        seen[case]=value
        count+=1
    assert set(seen)==set(JOINT)
    return dict(certificates=count,instances=len(seen))

def dense():
    duals=cuts=0
    for (case,n),series in grouped('dense','case','n').items():
        if case=='latin':
            lo,hi,hist=latin(n)
            a,b=maps(n)
            packing(lo,a,n-1)
            packing(hi,b,n)
            k=n
        else:
            data={(x,y,z) for x,y,z in product(range(n),repeat=3) if 0 in (x,y,z)}
            hist=pair_counts(data)
            k=3
            packing(data,[(0,1,2),(2,0,1),(1,2,0)],k)
        for r in series:
            if r['method']=='cuts':
                assert len(r['cuts'])==3
                for order,cut in zip(ORDERS,r['cuts']):
                    assert len(set(map(tuple,cut)))==len(cut)==k==r['dual_ub']
                    assert verifies_separator(edges(hist,order),cut)
                    cuts+=1
            elif 'certificate' in r:
                ub=upper_bound(hist,loadz(proof(r)))
                assert ub==r['dual_ub'] and ub>=k
                assert ub==min(r['signed_bounds'].values())==r['signed_bounds'][str(r['chosen_sign'])]
                if r['status']=='Optimal':assert ub==k and abs(r['objective']-k)<1e-4
                duals+=1
            else:assert r['status'] in ('Time limit reached','Unknown') and r['dual_ub'] is None
    return dict(duals=duals,projected_cuts=cuts)

def weekly():
    sg.RESULTS=OUT
    logs=read('bare-summary-stats')['repetitions']
    ids=[]
    for i,rec in enumerate(logs,1):
        replay=sg.replay(i)
        assert replay['complete'] and replay['errors']=={}
        for k in ('counts','residuals','proof_sha256','complete'):
            assert replay[k]==rec['replay'][k]
        assert rec['rep']==i and rec['proof_bytes']==(OUT/f'bare-summary-r{i}-proofs.json.gz').stat().st_size
        ids.append(replay['proof_sha256'])
    inputs,_=sg.load_pairs()
    result=Counter()
    per_source={}
    for source,weeks in inputs.items():
        totals=Counter()
        for w,triplet in weeks.items():
            cells,groups,_=sg.sc.replay_join(triplet)
            singletons={idx[0] for idx in groups.values() if len(idx)==1}
            ambiguous=len(singletons)<len(cells)
            extra=len(cells)-sum(t[2] for t in triplet[0])
            assert extra>=0
            tag=source+'/'+w
            kind=replay['residuals'].get(tag,{}).get('support','forced')
            assert kind in {'forced','disjunction','alternative'}
            exact=kind!='alternative'
            assert ambiguous or exact
            totals.update(dict(weeks=1,ambiguous=int(ambiguous),support_exact=int(exact),
                               ambiguous_exact=int(ambiguous and exact),over_ten=int(extra>10),
                               over_ten_exact=int(extra>10 and exact)))
        result.update(totals)
        per_source[source]=dict(totals)
    assert sum(t for k,t in replay['counts'].items() if k.startswith('support_'))==result['weeks']==351
    assert result['support_exact']==replay['counts']['support_forced']+replay['counts']['support_disjunction']
    command=[sys.executable,'-I','-S','-B','decisive_requests.py','verify','results/query-supports.json.gz',
             'results/decisive-requests.json.gz','--sizes','results/decisive-populations.json']
    requests=json.loads(subprocess.check_output(command,cwd=ART))
    assert len(requests)==replay['counts']['support_alternative']
    return dict(**result,by_source=per_source,replay_passes=len(ids),distinct_payloads=len(set(ids)),requests=requests)

def release(summary):
    sys.path.insert(0,str(SUP/'checks'))
    import release_costs as costs
    for case in LEIPZIG:
        a,b=lr.inputs(case)
        g,y=lr.interface(a,b)
        p=costs.build_view(lr,g,y)
        payload=costs.encode(p)
        r=costs.check_view(lr,g,y,json.loads(payload))
        item=summary['release'][case]
        assert all(v==item[key] for key,v in r.items())
        assert len(gzip.compress(payload,compresslevel=9,mtime=0))==item['gzip_bytes']
    return len(LEIPZIG)

def baselines(summary):
    tags=json.loads(reference('verify_saved.py'))
    expected={k:v['optimum'] for k,v in summary['flow'].items()}
    expected['tags-tag']=tags['tree']
    records=rows('baseline')
    follow=rows('cutoff_confirmation')
    assert {(r['case'],r['method']) for r in follow}=={(r['case'],r['method']) for r in records
            if not r['trial'] and r['result']=='timeout' and r['case'].startswith('bib-')}
    assert len(follow)==len({(r['case'],r['method']) for r in follow})
    for r in follow:
        events=list(map(json.loads,(OUT/r['trace']).read_text().splitlines()))
        assert len(events)==r['events'] and (events[-1] if events else None)==r['snapshot']
        assert all(0<=event['at_s']<=60 for event in events)
        actual=expected[r['case']]
        assert all(e['lower'] is None or e['lower']<=actual+1e-5 for e in events)
        assert all(e['upper'] is None or e['upper']>=actual-1e-5 for e in events)
        assert all(a['at_s']<=b['at_s'] for a,b in zip(events,events[1:]))
        if r['result']=='ok':assert r['returned']['result']=='ok'
    for r in records+[item['returned'] for item in follow if item['returned']]:
        case=r['case']
        value=expected[case]
        assert r['elapsed_s']>0
        if case!='tags-tag' and 'join_size' in r:assert r['join_size']==summary['flow'][case]['witnesses']
        if r['result']=='ok':
            assert r['solver_status']=='Optimal' and r['elapsed_s']<=60
            assert abs(r['details']['value']-value)<1e-5
        else:assert r['result']=='timeout'
    return dict(movielens=tags,trials=len(records),guarded_trials=len(follow),
                timed_out_screens=sum(r['result']=='timeout' and r['trial']==0 for r in records))

def audit():
    summary=aggregate()
    assert read('results')==summary
    assert summary['host']['zip_sha256']==digest(SUP/'inputs/experiments.zip')
    with zipfile.ZipFile(SUP/'inputs/experiments.zip') as z:
        for file in z.namelist():
            if not file.endswith('/') and file.startswith('artifact/'):
                assert z.read(file)==(WORK/file).read_bytes(),file
    out={'baseline':baselines(summary),'release':release(summary)}
    for name,fn in [('simple',lambda:simple(summary)),('real',real),('joint',joint),
                    ('stress',stress),('dense',dense),('weekly',weekly)]:
        print('Checking',name,flush=True)
        out[name]=fn()
    out['flow_certificates']=sum('certificate' in r for kind in ('simple','real') for r in rows(kind))
    out['results_sha256']=digest(OUT/'results.json')
    return out

if __name__=='__main__':
    result=audit()
    if (OUT/'verified.json').exists():
        assert result==read('verified')
    else:save('verified.json',result)
    print(json.dumps(result,indent=2))
