"""Time archive procedures without changing the reference archive."""
from common import *
import shutil

def cmd(filename,args):
    with (OUT/filename).open('xb') as f:
        subprocess.run([sys.executable,'-B',*map(str,args)],check=True,stdout=f,cwd=WORK)
if __name__=='__main__':
    print(now(),'release costs',flush=True)
    cmd('phases.json',['-I','-S',SUP/'checks/flow_phases.py'])
    cmd('release.json',[SUP/'checks/release_costs.py',ART,'--runs','5'])
    print(now(),'weekly 3 repetitions',flush=True)
    # Use an independent working copy as the archived program writes to results/.
    wk=WORK/'weekly'
    shutil.copytree(ART,wk)
    cmd('weeks.log',[wk/'summary_generation.py','run','--runs','3'])
    for item in ['stats.json']+[f'r{i}-{s}' for i in range(1,4) for s in ('cases.json','proofs.json.gz')]:
        file='bare-summary-'+item
        with (OUT/file).open('xb') as f:f.write((wk/'results'/file).read_bytes())
    stats=json.loads((OUT/'bare-summary-stats.json').read_bytes())
    assert len(stats['repetitions'])==3 and all(t['replay']['complete'] for t in stats['repetitions'])
    print(now(),'weekly proofs OK',flush=True)
