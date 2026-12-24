"""Check the article's main examples and certificates using only Python 3.

Run from the extracted supplement. No solver, network or raw downloads
are used. For the separate Lean projects and the full protocol see REPLAY.md.
"""
from hashlib import sha256
from pathlib import Path
from shutil import copytree
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import sys

ROOT = Path(__file__).resolve().parent


def check_archive():
    lines = (ROOT / 'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    for line in lines:
        expected, name = line.split('  ', 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise SystemExit('Checksum mismatch for ' + name)
    print(f'OK  {len(lines)} file checksums', flush=True)


def check(cwd, label, *args):
    result = run([sys.executable, '-E', '-s', '-S', '-B', *args], cwd=cwd,
                 stdout=PIPE, stderr=STDOUT, text=True, encoding='utf-8', errors='replace')
    if result.returncode:
        print(result.stdout)
        raise SystemExit(f'Failed: {label} ({args[0]})')
    print('OK  ' + label, flush=True)
    if '--verbose' in sys.argv:
        print(result.stdout.rstrip())


def main():
    check_archive()
    check(ROOT, 'Tables 3–8: M5 log aggregates, release statistics and historical controls', 'checks/article_tables.py')
    with TemporaryDirectory(prefix='join-replay-') as tmp:
        local = Path(tmp)
        copytree(ROOT / 'checks', local / 'checks')
        with ZipFile(ROOT / 'inputs' / 'experiments.zip') as source:
            source.extractall(local / 'replay')
        art = local / 'replay' / 'artifact'
        check(local, 'Figures 1, 3 and Section 3: lift and crosswalk', 'checks/worked_crosswalk.py')
        check(art, 'Section 3: matching threshold', 'matching_threshold_check.py')
        check(art, 'Lemma 4.2 and Theorem 7.5: subdivision and pair recovery', 'ambiguity_two.py')
        check(local, 'Theorem 6.1: equal base sizes and join sizes', 'checks/equal_size.py')
        check(local, 'Theorem 6.1: adjacent scopes', 'checks/adjacent_scopes.py')
        check(local, 'Theorem 7.1: two-label controls', 'checks/split_endpoint_controls.py')
        check(art, 'Theorem 7.2: quantified choices', 'quantified_supports_check.py')
        check(art, 'Section 7.2: the 12 and 11 examples', 'tiny_quantified_examples.py', '--compare-encoder')
        check(local, 'Section 7.2: fixed row counts', 'checks/fixed_population.py')
        check(art, 'Theorem 8.3: footprint bounds', 'verify_gap.py')
        check(art, 'Section 9.1: Leipzig records and both endpoints', 'leipzig_release.py')
        check(art, 'Table 7: support and histogram certificates', 'summary_certificates.py', 'verify')
        check(local, 'Table 7: stratification by candidate count', 'checks/weekly_strata.py', str(art / 'results'))
        check(art, 'Section 9.3: three support-only requests', 'point_requests.py', 'verify',
              'results/query-supports.json.gz', '--plan', 'results/query-plan.json.gz',
              '--answers', 'results/query-answers.json.gz', '--transcript', 'results/query-transcript.json.gz')
        check(art, 'Section 9.3: both possible replies in each week', 'decisive_requests.py', 'verify',
              'results/query-supports.json.gz', 'results/decisive-requests.json.gz',
              '--sizes', 'results/decisive-populations.json')
        check(local, 'Section 9.3: ten gateways, supports', 'checks/gateway_support.py')
        check(local, 'Section 9.3: ten gateways, row count', 'checks/gateway_population.py')
        check(art, 'Section 9.4: branching proofs and negative controls', 'packing_proofs.py', 'replay')
        check(art, 'Section 9.4: Latin controls', 'latin_expansion.py', 'verify')
        check(art, 'Section 9.4: zero-plane controls', 'hub_planes.py', 'verify')
        check(local, 'Historical support experiment: six saved rows', 'checks/support_stress/report_table.py')
    print('All 22 checks passed. See REPLAY.md for raw data, timings and Lean.')


if __name__ == '__main__':
    main()
