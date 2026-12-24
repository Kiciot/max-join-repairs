"""Return actual full repairs, not just cardinalities, for all timed flow methods."""
from common import *
import ctypes, gzip, gc
import numpy as np
import duckdb
from collections import Counter,defaultdict
from time import perf_counter as clock
from prepare import load_case,scale
from compiler import compile_repair,check
from census import SCHEMA, facts
from pathflow import solve_path,directed_blocks,make_repair,verifies_separator
DYLIB=WORK/'libfastflow.dylib'
if not DYLIB.exists() or DYLIB.stat().st_mtime < (ROOT/'fastflow.cpp').stat().st_mtime:
    subprocess.run(['clang++','-std=c++17','-O3','-dynamiclib',str(ROOT/'fastflow.cpp'),'-o',str(DYLIB)],check=True)
lib = ctypes.CDLL(str(DYLIB))
lib.solve_layered_flow.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.POINTER(ctypes.c_int)),
    ctypes.POINTER(ctypes.POINTER(ctypes.c_int)),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
]
lib.solve_layered_flow.restype = ctypes.c_int

def run_cpp_flow(n_nodes_list, edge_arrays):
    L = len(n_nodes_list)
    n_arr = (ctypes.c_int * L)(*n_nodes_list)
    m_arr = (ctypes.c_int * max(1, L - 1))(*([len(u) for u, _ in edge_arrays] or [0]))
    u_ptrs = (ctypes.POINTER(ctypes.c_int) * max(1, L - 1))()
    v_ptrs = (ctypes.POINTER(ctypes.c_int) * max(1, L - 1))()
    for i, (u, v) in enumerate(edge_arrays):
        u_ptrs[i] = u.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
        v_ptrs[i] = v.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    max_k = min(n_nodes_list) if n_nodes_list else 0
    out_paths = np.empty(max_k * L, dtype=np.int32)
    out_cl = np.empty(max_k, dtype=np.int32)
    out_cv = np.empty(max_k, dtype=np.int32)
    k = lib.solve_layered_flow(
        L, n_arr, m_arr, u_ptrs, v_ptrs,
        out_paths.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        out_cl.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        out_cv.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
    )
    assert k >= 0, "C++ flow internal mismatch"
    return k, out_paths[:k * L].reshape((k, L)), list(zip(out_cl[:k].tolist(), out_cv[:k].tolist()))

def checked_flow(sizes,edges):
    assert len(edges)+1==len(sizes) and all(0<n<2**29 for n in sizes)
    args=[]
    for k,(x,y) in enumerate(edges):
        assert x.ndim==y.ndim==1 and x.dtype.kind in 'iu' and y.dtype.kind in 'iu'
        assert len(x)==len(y) and len(x)<2**31
        for idx,t in enumerate((x,y)):
            assert not len(t) or (t.min()>=0 and t.max()<sizes[k+idx])
        args.append((np.ascontiguousarray(x,np.int32),np.ascontiguousarray(y,np.int32)))
    return run_cpp_flow(sizes,args)

def save_proof(file,obj):
    payload=gzip.compress(json.dumps(obj,separators=(',',':')).encode(),compresslevel=4,mtime=0)
    with (OUT/file).open('xb') as f:f.write(payload)
    return hashlib.sha256(payload).hexdigest()

def setup():
    return duckdb.connect(':memory:',config={'threads':1})

def put(db,name,cols):
    frame={f'c{i}':np.asarray(col,dtype=object if isinstance(col[0],str) else None) for i,col in enumerate(cols)}
    db.register('incoming',frame)
    db.execute(f'CREATE TABLE {name} AS SELECT * FROM incoming')
    db.unregister('incoming')

def real_inputs(case):
    def load(n):return json.loads(gzip.decompress((ART/n).read_bytes()))
    if case=='year':
        rows={k:set(map(tuple,v)) for k,v in load('year-input.json.gz').items()}
        rows['b']={(y,x) for x,y in rows['a']}
        rows['d']={(z,y) for y,z in rows['c']}
        mapped={x for x,y in rows['a']}
        rows['p']={(x,u) for x,u in rows['p'] if x in mapped}
        schema=dict(a='xy',b='yx',c='yz',d='zy',p='xu',q='yu',s='yv',t='zv')
        queries=[
        """SELECT a.c0, a.c1, ANY_VALUE(p.c1)
           FROM a SEMI JOIN b ON a.c0=b.c1 AND a.c1=b.c0
           JOIN p ON p.c0=a.c0 JOIN q ON q.c0=a.c1 AND p.c1=q.c1 GROUP BY a.c0,a.c1""",
        """SELECT c.c0, c.c1, ANY_VALUE(s.c1)
           FROM c SEMI JOIN d ON c.c0=d.c1 AND c.c1=d.c0
           JOIN s ON s.c0=c.c0 JOIN t ON t.c0=c.c1 AND s.c1=t.c1 GROUP BY c.c0,c.c1"""]
        full="""SELECT count(*) FROM a JOIN b ON a.c0=b.c1 AND a.c1=b.c0
        JOIN c ON a.c1=c.c0 JOIN d ON c.c1=d.c0 AND c.c0=d.c1
        JOIN p ON p.c0=a.c0 JOIN q ON q.c0=a.c1 AND p.c1=q.c1
        JOIN s ON s.c0=c.c0 JOIN t ON t.c0=c.c1 AND s.c1=t.c1"""
        def attr(name):
            res=defaultdict(set)
            for a,b in rows[name]:res[a].add(b)
            return res
        p,q,s,t=map(attr,'pqst')
        xy=Counter(y for x,y in rows['a'] for a in p[x]&q[y])
        yz=Counter(y for y,z in rows['c'] for a in s[y]&t[z])
        independent=sum(cnt*yz[y] for y,cnt in xy.items())
        return rows,schema,queries,full,independent,1884
    data=load('census-input.json.gz')
    rows=facts(data)
    queries=[
        """SELECT o.c1,o.c0 FROM old_parent o SEMI JOIN old_select i ON o.c0=i.c1 AND o.c1=i.c0""",
        """SELECT l.c0,l.c1,ANY_VALUE(l.c4) FROM land_row l SEMI JOIN positive p ON p.c0=l.c4
           SEMI JOIN forward f ON l.c0=f.c0 AND l.c1=f.c1
           SEMI JOIN backward b ON l.c0=b.c1 AND l.c1=b.c0 WHERE l.c2=l.c3 GROUP BY l.c0,l.c1""",
        """SELECT o.c0,o.c1 FROM new_parent o SEMI JOIN new_select i ON o.c0=i.c1 AND o.c1=i.c0"""]
    full="""SELECT count(*) FROM old_parent o JOIN old_select i ON o.c0=i.c1 AND o.c1=i.c0
        JOIN land_row l ON o.c0=l.c0 JOIN positive p ON p.c0=l.c4 JOIN forward f ON l.c0=f.c0 AND l.c1=f.c1
        JOIN backward b ON l.c0=b.c1 AND l.c1=b.c0 JOIN new_parent u ON u.c0=l.c1
        JOIN new_select v ON u.c0=v.c1 AND u.c1=v.c0 WHERE l.c2=l.c3"""
    orig,latest=dict(data['old']),dict(data['new'])
    independent=sum(1 for a,b,w in data['parts'] if a in orig and b in latest and a[:2]==b[:2] and w>0)
    return rows,SCHEMA,queries,full,independent,2334

def real_sql(db,case,schema,queries):
    start=clock()
    supports=[db.execute(q).fetchall() for q in queries]
    sql_end=clock()
    # Compress only the active values. Keep rows and their extension data.
    dictionaries=[{} for _ in range(len(queries)+1)]
    pairs=[]
    ext=[]
    for i,rel in enumerate(supports):
        left,right=dictionaries[i:i+2]
        a=np.empty(len(rel),dtype=np.int32)
        b=np.empty(len(rel),dtype=np.int32)
        aux={}
        for j,row in enumerate(rel):
            x,y=row[:2]
            a[j]=left.setdefault(x,len(left))
            b[j]=right.setdefault(y,len(right))
            if len(row)==3:aux[x,y]=row[2]
        ext.append(aux)
        pairs.append((a,b))
    decode=[list(t) for t in dictionaries]
    size,paths,cut=checked_flow(list(map(len,decode)),pairs)
    cut=[(i,decode[i][j]) for i,j in cut]
    flow_end=clock()
    # Fill all blocks, including rows absent from the restricted support.
    # DISTINCT ON selects an entire input tuple, even on unchosen blocks.
    repair={r:{row[0]:row for row in db.execute(f'SELECT DISTINCT ON(c0) * FROM {r}').fetchall()} for r in schema}
    for path in paths.tolist():
        vals=[decode[i][idx] for i,idx in enumerate(path)]
        if case=='year':
            x,y,z=vals
            env=dict(x=x,y=y,z=z,u=ext[0][x,y],v=ext[1][y,z])
        else:
            p,t,u,q=vals
            env=dict(p=p,t=t,u=u,q=q,s=t[:2],w=ext[1][t,u])
        for r,scope in schema.items():
            row=tuple(env[v] for v in scope)
            repair[r][row[0]]=row
    done=clock()
    phases=dict(sql_s=sql_end-start,encode_and_flow_s=flow_end-sql_end,repair_s=done-flow_end)
    return size,repair,[cut],phases

def real_run(case):
    rows,schema,queries,full,wanted,opt=real_inputs(case)
    db=setup()
    for k,rel in rows.items():put(db,k,list(zip(*sorted(rel))))
    witness_count=db.execute(full).fetchone()[0]
    assert witness_count==wanted
    base=sum(map(len,rows.values()))
    print(now(),case,base,witness_count,flush=True)
    for i in range(6):
        methods=['python','sql_cpp']
        if i%2:methods.reverse()
        for method in methods:
            gc.collect()
            start=clock()
            if method=='python':
                k,repair,cuts=compile_repair(schema,rows)
                fields={}
            else:k,repair,cuts,fields=real_sql(db,case,schema,queries)
            end=clock()
            assert k==opt and check(schema,rows,repair,cuts,k), (case,method,k)
            checked=clock()
            if i==1:
                fn=f'{case}-{method}.json.gz'
                fields['certificate']=fn
                fields['certificate_sha256']=save_proof(fn,dict(case=case,optimum=k,repair={r:list(by_key.values()) for r,by_key in repair.items()},cuts=cuts))
            del repair,cuts
            emit('real',case=case,method=method,trial=i,elapsed_s=end-start,check_s=checked-end,verified=True,facts=base,witnesses=witness_count,optimum=k,**fields)
            print(method,i,round((end-start)*1000,2),flush=True)
    db.close()

def arrays(ab,bc):
    # Resident columns for each of the four directed tables.
    def pair(relation):
        m=np.array(sorted(relation),dtype=np.int32)
        return (m[:,0].copy(),m[:,1].copy())
    return pair(ab),pair(bc)

def repair_arrays(ab,bc,sizes,paths):
    nx,ny,nz=sizes
    rx,ry,sy,sz=[np.full(n,-1,dtype=np.int32) for n in (nx,ny,ny,nz)]
    x,y=ab
    v,z=bc
    rx[x]=y
    ry[y]=x
    sy[v]=z
    sz[z]=v
    i,j,k=paths.T
    rx[i]=j
    ry[j]=i
    sy[j]=k
    sz[k]=j
    return rx,sz,ry,sy

def verify_arrays(ab,bc,sizes,repair,cut,k):
    nx,ny,nz=sizes
    x,y=ab
    v,z=bc
    rx,sz,ry,sy=repair
    for a,b,r in [(x,y,rx),(z,v,sz),(y,x,ry),(v,z,sy)]:
        # Check that the choices for every active key are input facts.
        hit=np.zeros(len(r),dtype=bool)
        hit[a[r[a]==b]]=True
        assert np.array_equal(hit,r>=0) and np.all(hit[a])
    mids=np.flatnonzero((ry>=0)&(sy>=0))
    found=(rx[ry[mids]]==mids)&(sz[sy[mids]]==mids)
    assert int(found.sum())==k
    blocked=[np.zeros(n,dtype=bool) for n in sizes]
    assert len(cut)==k
    for layer,node in cut:
        assert 0<=layer<3 and 0<=node<sizes[layer] and not blocked[layer][node]
        blocked[layer][node]=True
    left=np.zeros(ny,dtype=bool)
    right=np.zeros(ny,dtype=bool)
    left[y[~blocked[0][x]]]=True
    right[v[~blocked[2][z]]]=True
    assert not np.any(left & right & ~blocked[1])

def db_support(db):
    pairs=[]
    for q in ('SELECT a.c0 AS x,a.c1 AS y FROM a SEMI JOIN b ON a.c0=b.c1 AND a.c1=b.c0',
              'SELECT c.c0 AS x,c.c1 AS y FROM c SEMI JOIN d ON c.c0=d.c1 AND c.c1=d.c0'):
        v=db.execute(q).fetchnumpy()
        pairs.append((v['x'],v['y']))
    return pairs

def simple_run(case):
    if case.startswith('scale'):
        _,s,d=case.split('-')
        n,d=int(s),int(d)
        ab,bc=scale(n,d)
        target=3*(n//2)//4+n-n//2
    else:
        ab,bc,_=load_case(ART/'instances'/(case+'.json.gz'))
        target={'bib-mapped':2153,'bib-prefix3':2168,'bib-prefix2':2188}[case]
    a,c=arrays(ab,bc)
    # Degree product evaluated on the actual input. No witness materialization.
    sizes=[int(a[0].max()+1),int(max(a[1].max(),c[0].max())+1),int(c[1].max()+1)]
    wc=int(np.bincount(a[1],minlength=sizes[1]) @ np.bincount(c[0],minlength=sizes[1]))
    if case.startswith('scale'):
        assert wc==n*d*d and len(ab)==len(bc)==n*d
    db=setup()
    for nm,cols in [('a',a),('b',a[::-1]),('c',c),('d',c[::-1])]:put(db,nm,cols)
    print(now(),case,'witnesses',wc,flush=True)
    methods=['cpp','sql_cpp','python']
    for i in range(6):
        for j in range(3):
            method=methods[(i+j)%3]
            gc.collect()
            start=clock()
            if method=='python':
                paths,cut=solve_path([ab,bc])
                r=make_repair(directed_blocks(ab,bc),paths)
                k=len(paths)
                end=clock()
                extra={}
            else:
                layers=db_support(db) if method=='sql_cpp' else (a,c)
                post_sql=clock()
                k,paths,cut=checked_flow(sizes,layers)
                post_flow=clock()
                rep=repair_arrays(a,c,sizes,paths)
                end=clock()
                extra=dict(support_s=post_sql-start,flow_s=post_flow-post_sql,repair_s=end-post_flow)
            assert k==target,(case,k,target)
            if method=='python':
                # Verification-only conversion, not part of the solve.
                rep=tuple(np.fromiter((m.get(j,-1) for j in range(n)),np.int32,count=n) for m,n in zip(r,(sizes[0],sizes[2],sizes[1],sizes[1])))
                del r
            verify_arrays(a,c,sizes,rep,cut,k)
            verify=clock()-end
            if i==1:
                file=f'{case}-{method}.npz'
                with (OUT/file).open('xb') as f:
                    np.savez_compressed(f,cut=np.array(cut,dtype=np.int32),rx=rep[0],sz=rep[1],ry=rep[2],sy=rep[3])
                extra.update(certificate=file,certificate_sha256=digest(OUT/file))
            emit('simple',case=case,trial=i,method=method,verified=True,optimum=k,elapsed_s=end-start,check_s=verify,
                 facts=2*(len(ab)+len(bc)),witnesses=wc,**extra)
            del rep,paths,cut
    db.close()

def tiny_checks():
    # Includes a matching that requires cancelling a previous path.
    from itertools import product
    import random
    rng=random.Random(42)
    for i in range(120):
        dims=[rng.randrange(1,7) for _ in range(2+i%4)]
        edges=[{(a,b) for a,b in product(range(x),range(y)) if rng.randrange(3)==0} for x,y in zip(dims,dims[1:])]
        if i==0:dims,edges=[2,2],[{(0,0),(0,1),(1,0)}]
        arr=[tuple(np.array(sorted(layer),dtype=np.int32).reshape((-1,2)).T) for layer in edges]
        k,p,c=checked_flow(dims,arr)
        assert k==len(solve_path(edges)[0])==len(set(c)) and verifies_separator(edges,c)
        assert all(len(set(col))==k for col in p.T)
        assert all((u,v) in e for row in p.tolist() for (u,v),e in zip(zip(row,row[1:]),edges))
    print('120 flow cross-checks OK')

if __name__=='__main__':
    tiny_checks()
    for case in ['bib-mapped','bib-prefix3','bib-prefix2','scale-1000-8','scale-10000-8','scale-20000-16','scale-50000-16','scale-100000-16']:
        simple_run(case)
        gc.collect()
    for case in ['year','census']:real_run(case)
