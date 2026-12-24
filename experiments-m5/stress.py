"""Select complete saved preimages atomically and check them before accepting results."""
from common import *
from engine import setup,put,save_proof
import gc
from time import perf_counter as clock
sys.path.insert(0,str(SUP/'checks/support_stress'))
import support_stress as ss

def query(db):
    answer=db.execute("""
        WITH good_g AS (
           SELECT g.c0 AS y, g.c1 AS v, ANY_VALUE(g.c2) AS w
           FROM g SEMI JOIN h ON g.c0=h.c0 AND g.c2=h.c1
           GROUP BY g.c0,g.c1
        ), good_f AS (
           SELECT f.c0 AS y,f.c1 AS u,ANY_VALUE(row(f.c2,good_g.w)) AS vw
           FROM f JOIN good_g ON f.c0=good_g.y AND f.c2=good_g.v
           GROUP BY f.c0,f.c1
        )
        SELECT e.c0,e.c1,ANY_VALUE(row(e.c2,good_f.vw)) AS suffix
        FROM e JOIN good_f ON e.c1=good_f.y AND e.c2=good_f.u
        GROUP BY e.c0,e.c1""").fetchall()
    return {(x,y):(x,y,u,v,w) for x,y,(u,(v,w)) in answer}

def run(k):
    data,truth,yz=ss.make_instance(96,k,20261129)
    db=setup()
    for key in ('E','F','G','H'):put(db,key,list(zip(*data[key])))
    for trial in range(6):
        methods=['stream','reuse','sql']
        for j in range(3):
            method=methods[(trial+j)%3]
            gc.collect()
            start=clock()
            if method=='stream':result,count=ss.streaming_join(data)
            elif method=='reuse':result,_=ss.separator_reuse(data)
            else:result=query(db)
            built=clock()
            supports=set(result) & set(data['R']) & {(x,y) for y,x in data['S']}
            other=set(data['T']) & {(y,z) for z,y in data['U']}
            size,paths=ss.root_flow(96,supports,other)
            end=clock()
            assert size==72 and len(result)==288 and other==yz
            if method=='stream':assert count==288*k**3
            ss.validate_preimages(data,result,truth)
            repair=ss.make_repair(data,result,paths)
            ss.check_repair_and_cut(data,repair,96,size)
            extra={}
            if trial==1:
                fn=f'stress-{k}-{method}.json.gz'
                h=save_proof(fn,dict(paths=paths,preimages=sorted(result.values())))
                extra=dict(certificate=fn,certificate_sha256=h)
            emit('stress',k=k,trial=trial,method=method,elapsed_s=built-start,root_s=end-built,verified=True,
                 optimum=size,supports=len(result),bindings=count if method=='stream' else 288*k**3,**extra)
    db.close()
    print(now(),k,flush=True)
if __name__=='__main__':
    for k in [2,4,8,16,24,32]:run(k)
