"""Record each attempt including unfinished ones. Validate all returned proofs."""
from common import *
import gzip
from itertools import product
from time import perf_counter as clock
import packing_proofs as pp
from correlation import greedy_rows,solve_joint,check_joint,components,NodeLimitReached
from pathflow import projected,directed_blocks,make_repair
def cases():
    for n,d,s in product((24,32),(4,6),range(5)):
        seed=7000003+1000*n+50*d+s
        yield f'{n}-{d}-{s}',pp.sampled(n,d,seed)

def rectangle(rs):
    start=clock()
    try:
        pk,tree,stats=solve_joint(rs,256,True,False,use_observed=True)
        dt=clock()-start
    except NodeLimitReached as ex:
        return dict(elapsed_s=clock()-start,certified=False,stats=dict(ex.stats)),None
    ab,bc=projected(rs)
    r=make_repair(directed_blocks(ab,bc,rs),pk)
    assert check_joint(rs,r,tree)
    return dict(elapsed_s=dt,certified=True,stats=stats,optimum=len(pk)),dict(packing=pk,tree=tree)

def row(rows,method,budget):
    start=clock()
    if method=='greedy':seed=greedy_rows(rows)
    else:seed,_=pp.mip_seed(rows,8)
    seeded=clock()
    proof,nodes,best=pp.prove(rows,seed,budget)
    solved=clock()
    record=dict(elapsed_s=solved-start,seed_s=seeded-start,seed_size=len(seed),nodes=nodes,
                certified=proof is not None,best=len(best))
    if proof is not None:
        k=pp.verify(rows,proof)
        record.update(check_s=clock()-solved,optimum=k)
        assert k==len(best)
    else:assert nodes==budget
    return record,proof

def run():
    pp.mip_seed([(0,0,0),(1,1,1)],8)
    for case,rows in cases():
        rs=set(rows)
        assert len(components(rs))==1
        opt=set()
        for method in ('rectangle','greedy','mip'):
            for budget in ([256] if method=='rectangle' else [256,2048]):
                r,proof=rectangle(rs) if method=='rectangle' else row(rows,method,budget)
                if proof is not None:
                    opt.add(r['optimum'])
                    payload=gzip.compress(pp.encoded(proof),compresslevel=9,mtime=0)
                    name=f'joint-{case}-{method}-{budget}.json.gz'
                    with (OUT/name).open('xb') as f:f.write(payload)
                    r.update(certificate=name,certificate_sha256=digest(OUT/name),gzip_bytes=len(payload))
                emit('joint',case=case,method=method,budget=budget,**r)
                if proof is not None:break
        assert len(opt)==1
        print(now(),case,opt,flush=True)
if __name__=='__main__':run()
