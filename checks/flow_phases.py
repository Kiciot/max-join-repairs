"""Time the archived split solver without changing the distribution. Run under Python 3.12."""
from datetime import datetime, timezone
from gzip import decompress
from hashlib import sha256
import json
from pathlib import Path
import platform
from runpy import run_path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
CASES = ('bib-mapped', 'bib-prefix3', 'bib-prefix2')
N = 9
DIGEST = '3e890f995df142e26f98568f2294f6c69a5785be8e717599ced881dd13d48485'


def solver(z):
    code = z.read('artifact/pathflow.py')
    if sha256(code).hexdigest() != DIGEST:
        raise ValueError('Different solver version')
    original = code.decode()
    timed = original
    # Timestamp only the boundaries. Preserve the returned paths and cut.
    for target in ('    while True:\n        level =', '    cut = [rv for j,rv'):
        if timed.count(target) != 1:
            raise ValueError('Unexpected phase boundary')
        timed = timed.replace(target, '    marks.append(clock())\n' + target)
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / 'pathflow.py'
        source.write_text(original, encoding='utf8')
        baseline = run_path(str(source))
        source.write_text(timed, encoding='utf8')
        instrumented = run_path(str(source), init_globals={'clock': perf_counter_ns, 'marks': []})
    return baseline, instrumented


def trial(module, edges, expected):
    marks = module['marks']
    marks.clear()
    start = perf_counter_ns()
    paths, cut = module['solve_path'](edges)
    repair = module['make_repair'](module['directed_blocks'](*edges), paths)
    end = perf_counter_ns()
    if (paths, cut) != expected or not module['check_split'](*edges, repair, cut):
        raise ValueError('Repair, path or cut mismatch')
    build, flow = marks
    return dict(build=build-start, flow=flow-build, extract_repair=end-flow, total=end-start)


def main():
    with ZipFile(ROOT / 'inputs/experiments.zip') as z:
        baseline, timed = solver(z)
        inputs = {}
        for case in CASES:
            raw = json.loads(decompress(z.read('artifact/instances/' + case + '.json.gz')))
            inputs[case] = [set(map(tuple, raw[col])) for col in ('left', 'right')]
    cpu = platform.processor()
    if platform.system() == 'Darwin':
        cpu = subprocess.check_output(['sysctl', '-n', 'machdep.cpu.brand_string'], text=True).strip()
    out = dict(time_utc=datetime.now(timezone.utc).isoformat(), solver_sha256=DIGEST,
               environment=[platform.python_implementation(), platform.python_version(),
                            platform.platform(), cpu], repeats=N, warmups_per_case=1, cases={})
    reference = {c: baseline['solve_path'](edges) for c, edges in inputs.items()}
    for c in CASES:
        trial(timed, inputs[c], reference[c])
        out['cases'][c] = dict(count=len(reference[c][0]), samples_ns=[])
    # Rotate the starting workload. Measure decoded inputs only, verify after timing.
    for i in range(N):
        for j in range(len(CASES)):
            c = CASES[(i+j) % len(CASES)]
            out['cases'][c]['samples_ns'].append(trial(timed, inputs[c], reference[c]))
    for data in out['cases'].values():
        samples = data['samples_ns']
        data['median_ms'] = {k: median(r[k] for r in samples) / 1e6 for k in samples[0]}
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
