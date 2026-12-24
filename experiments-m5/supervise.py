"""Enforce a parent-side deadline even when a solver stays in native code."""
from common import *
import subprocess,selectors,signal
from baseline import schedule
def inputs():
    p=OUT/'baseline.jsonl'
    return [json.loads(row) for row in p.read_text().splitlines()] if p.exists() else []
def do_job(case,method):
    p=subprocess.Popen([sys.executable,'-u','-B',__file__,case,method],stdout=subprocess.PIPE)
    sel=selectors.DefaultSelector()
    sel.register(p.stdout,selectors.EVENT_READ)
    deadline=None
    seen=0
    try:
        while True:
            delay=None if deadline is None else max(0,deadline-time.monotonic())
            if not sel.select(delay):
                if p.poll() is None:
                    p.terminate()
                    try:p.wait(3)
                    except subprocess.TimeoutExpired:p.kill();p.wait()
                if not any((r['case'],r['method'],r['trial'])==(case,method,seen) for r in inputs()):
                    emit('baseline',case=case,method=method,trial=seen,elapsed_s=60+time.monotonic()-deadline,
                         result='timeout',solver_status='Parent wall limit',details={})
                print(now(),case,method,'parent cutoff')
                return
            buf=p.stdout.readline()
            if not buf:break
            line=buf.decode().strip()
            if line.startswith('START '):
                deadline=float(line.split()[-1])+60
            else:
                print(line,flush=True)
                if line.split() and line.split()[0].isdigit():
                    deadline=None
                    seen+=1
        if p.wait():raise RuntimeError((case,method,'worker failed'))
    finally:
        sel.close()
        if p.poll() is None:p.kill();p.wait()
if __name__=='__main__':
    if len(sys.argv)>1:
        import baseline
        original=baseline.gc.collect
        def go():
            original()
            print('START',time.monotonic(),flush=True)
        baseline.gc.collect=go
        baseline.job(*sys.argv[1:])
    else:
        if not (OUT/'baseline_plan.json').exists():
            save('baseline_plan.json',dict(code=digest(ROOT/'baseline.py'),jobs=list(schedule())))
        for a,b in schedule():
            if any(r['case']==a and r['method']==b for r in inputs()): continue
            if b in ('rc2','raw_rc2','ihs'):
                do_job(a,b)
            else:
                import baseline
                baseline.job(a,b)
