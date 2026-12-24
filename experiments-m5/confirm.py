"""One externally timed diagnostic for every unsuccessful Leipzig screen."""
from common import *
import inspect,math

def worker(case,method):
    import baseline as b
    dest=OUT/f'trace-{case}-{method}.jsonl'
    prior=None
    def trace(lower,upper):
        nonlocal prior
        t=time.perf_counter()-t0
        def numeric(a):
            return a if a is not None and math.isfinite(a) and abs(a)<1.e12 else None
        pair=(numeric(lower),numeric(upper))
        if t>60 or pair==prior or pair==(None,None):return
        prior=pair
        data=dict(at_s=t,lower=pair[0],upper=pair[1])
        with dest.open('a') as fp:fp.write(json.dumps(data,allow_nan=False)+'\n')
    def begin(tic):
        nonlocal t0
        t0=tic
        print('BEGIN',tic,flush=True)
    t0=None
    def install(fn,replacements):
        src=inspect.getsource(fn)
        for left,right in replacements:
            assert src.count(left)==1,left
            src=src.replace(left,right)
        exec(compile(src,'<instrumented '+fn.__name__+'>','exec'),vars(b))
    b.trace=trace
    b.begin_diagnostic=begin
    install(b.job,[('for i in range(6):','for i in range(1):'),
                   ('tic=time.perf_counter()','tic=time.perf_counter()\n        begin_diagnostic(tic)')])
    if method=='rc2':
        install(b.run_rc2_with_timeout,[('state["cost_lb"] = self.cost','state["cost_lb"] = self.cost\n            trace(None,total_witnesses-self.cost)')])
    elif method=='ihs':
        install(b.run_ihs_with_timeout,[
            ('            hs_set = set()', '            trace(total_witnesses-state["ub"],total_witnesses-state["lb"])\n            hs_set = set()'),
            ('                    hs_set = {i', '                    trace(total_witnesses-state["ub"],total_witnesses-state["lb"])\n                    hs_set = {i'),
            ('                            state["ub"] = cost','                            state["ub"] = cost\n                            trace(total_witnesses-state["ub"],total_witnesses-state["lb"])')])
    elif method=='witness':
        class Observed(b.hs.Highs):
            def __init__(self):
                super().__init__()
                def callback(event):
                    d=event.data_out
                    trace(d.mip_primal_bound,d.mip_dual_bound)
                self.cbMipInterrupt.subscribe(callback)
                self.cbMipImprovingSolution.subscribe(callback)
        b.hs.Highs=Observed
    else:raise ValueError(method)
    b.job(case,method)

def diagnostic(case,method):
    work=WORK/'guarded'/f'{case}-{method}'
    work.mkdir(parents=True)
    print(now(),case,method,flush=True)
    proc=subprocess.Popen([sys.executable,'-u','-B',__file__,case,method],text=True,stdout=subprocess.PIPE,
                          env=dict(os.environ,M5_OUT=str(work)),cwd=ROOT)
    try:
        for line in proc.stdout:
            if line.startswith('BEGIN '):
                t0=float(line.split()[1])
                break
        else:raise RuntimeError('worker did not start')
        try:
            status=proc.wait(timeout=max(0,t0+60-time.perf_counter()))
            if status:raise RuntimeError((case,method,'worker error',status))
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:proc.wait(3)
            except subprocess.TimeoutExpired:proc.kill();proc.wait()
        elapsed=time.perf_counter()-t0
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
    fn=f'trace-{case}-{method}.jsonl'
    data=(work/fn).read_bytes() if (work/fn).exists() else b''
    with (OUT/fn).open('xb') as f:f.write(data)
    events=list(map(json.loads,data.splitlines()))
    log=work/'baseline.jsonl'
    returned=json.loads(log.read_bytes()) if log.exists() else None
    result=returned['result'] if returned else 'timeout'
    emit('cutoff_confirmation',case=case,method=method,trial=0,result=result,elapsed_s=elapsed,
         returned=returned,trace=fn,events=len(events),snapshot=events[-1] if events else None)
    print(now(),case,method,result,elapsed,len(events),events[-1:] or None,flush=True)
if __name__=='__main__':
    if len(sys.argv)>1:worker(*sys.argv[1:])
    else:
        for r in map(json.loads,(OUT/'baseline.jsonl').read_text().splitlines()):
            if r['case'].startswith('bib-') and r['result']=='timeout' and not r['trial']:
                diagnostic(r['case'],r['method'])
        (OUT/'cutoff_confirmation.jsonl').touch(exist_ok=True)
