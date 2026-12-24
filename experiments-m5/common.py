"""Run the M5 measurements against the supplement's archived inputs."""
import sys, os, time, hashlib, tempfile, json, platform, subprocess, zipfile
from pathlib import Path
from datetime import datetime,timezone
if not __debug__: raise RuntimeError('Checks require assertions')
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
ROOT=Path(__file__).resolve().parent
SUP=ROOT.parent
OUT=Path(os.environ.get('M5_OUT',str(ROOT/'raw'))).resolve()
OUT.mkdir(exist_ok=True,parents=True)
WORK=Path(os.environ['M5_WORK']).resolve()
ART=WORK/'artifact'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def now(): return datetime.now(timezone.utc).isoformat()
def save(file,data):
    with (OUT/file).open('x') as f:
        json.dump(data,f,indent=2,allow_nan=False)
        f.write('\n')
def emit(name,**row):
    with (OUT/(name+'.jsonl')).open('a') as f:
        f.write(json.dumps(dict(utc=now(),**row),allow_nan=False)+'\n')
        f.flush()
        os.fsync(f.fileno())
def init():
    import highspy,duckdb,pysat,numpy
    sha=digest(SUP/'inputs/experiments.zip')
    with zipfile.ZipFile(SUP/'inputs/experiments.zip') as z:
        for file in z.namelist():
            if file.endswith('/') or not file.startswith('artifact/'): continue
            assert z.read(file)==(WORK/file).read_bytes(),file
    save('host.json',dict(utc=now(),zip_sha256=sha,system=platform.platform(),
        cpu=subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip(),
        ram_bytes=int(subprocess.check_output(['sysctl','-n','hw.memsize'])),
        python=platform.python_version(),numpy=numpy.__version__,pysat=pysat.__version__,
        highs=highspy.Highs().version(),duckdb=duckdb.__version__,compiler=subprocess.check_output(['clang++','--version'],text=True).splitlines()[0],
        threads=1,hashseed=os.environ.get('PYTHONHASHSEED'),load_start=os.getloadavg()))
sys.path.insert(0,str(ART))
if __name__=='__main__':init()
