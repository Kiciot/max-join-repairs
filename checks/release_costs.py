#!/usr/bin/env python3
"""Replay release-only and full-record certificates and report their separate costs."""
import argparse
import gzip
import json
import platform
import statistics
import sys
import time
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import or_
from pathlib import Path


def timed(function, *args):
    start = time.perf_counter()
    value = function(*args)
    return value, time.perf_counter() - start


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def small_release(graph, labels):
    return (bool(graph) and 1 <= len(labels) <= 3
            and all(len({edge[j] for edge in graph}) <= 3 for j in (0, 1)))


def finite_split_witnesses(graph, labels):
    """Use the finite control's exact packing routine for one to three labels."""
    from outer_release_controls import OuterGraph, bits

    xs, zs = (sorted({edge[j] for edge in graph}) for j in (0, 1))
    oracle = OuterGraph(len(xs), len(zs))
    edges = [(xs[x], zs[z]) for x, z in oracle.edges]
    target = sum(1 << i for i, edge in enumerate(edges) if edge in graph)
    rectangles = [mask for mask in oracle.rectangles if not mask & ~target]
    witnesses = {}
    for layers in combinations_with_replacement(rectangles, len(labels)):
        if reduce(or_, layers, 0) == target:
            size = oracle.packing(layers)
            witnesses.setdefault(size, layers)
    if not witnesses:
        raise ValueError('no rectangle realization on the released labels')

    def factors(size):
        result = []
        for mask in witnesses[size]:
            members = [edges[i] for i in bits(mask)]
            result.append([sorted({a for a, _ in members}), sorted({c for _, c in members})])
        return result

    lo, hi = min(witnesses), max(witnesses)
    return dict(method='finite', lower=lo, upper=hi, low=factors(lo), high=factors(hi))


def verify_finite_view(lib, graph, labels, certificate):
    lib.need(small_release(graph, labels), 'outside finite replay dimensions')
    expected = finite_split_witnesses(graph, labels)
    out = dict(split_min=expected['lower'], split_max=expected['upper'])
    for side, bound in [('low', 'lower'), ('high', 'upper')]:
        lib.need(certificate[bound] == expected[bound], 'incorrect universal endpoint')
        rects = [(tuple(a), tuple(c)) for a, c in certificate[side]]
        ab = {(a, b) for b, (xs, _) in zip(labels, rects) for a in xs}
        bc = {(b, c) for b, (_, zs) in zip(labels, rects) for c in zs}
        paths, cut = lib.solve_path([ab, bc])
        lib.need(len(paths) == expected[bound], 'rectangle assignment misses its endpoint')
        out[side + '_rows'] = lib.check_table(rects, labels, graph, paths, cut)
    return out


def build_view(lib, graph, labels):
    if small_release(graph, labels):
        return finite_split_witnesses(graph, labels)
    cover, witness = lib.cover_and_witness(graph)
    matching, cut = lib.solve_path([graph])
    lib.need(0 < len(cover) <= len(matching) <= len(labels),
             'catalog certificate requires the outer matching to fit the released labels')
    lib.need(any(len(x) == 1 or len(z) == 1 for x, z in cover),
             'catalog certificate requires a star in the selected rectangle cover')
    high, _ = lib.stars(graph, cut, matching, len(labels))
    padded = [cover[lib.padding_star(cover)]] * (len(labels) - len(cover))
    return dict(incompatible=witness, outer_matching=matching, outer_cut=cut,
                low=cover + padded, high=high)


def check_view(lib, graph, labels, certificate):
    if certificate.get('method') == 'finite':
        return verify_finite_view(lib, graph, labels, certificate)
    witness = [tuple(edge) for edge in certificate['incompatible']]
    matching = [tuple(edge) for edge in certificate['outer_matching']]
    cut = [tuple(vertex) for vertex in certificate['outer_cut']]
    low = [(tuple(left), tuple(right)) for left, right in certificate['low']]
    high = [(tuple(left), tuple(right)) for left, right in certificate['high']]
    lower, upper = len(witness), len(matching)
    lib.need(0 < lower <= upper <= len(labels), 'endpoint order')
    lib.check_flow([graph], matching, cut)

    cover = low[:lower]
    lib.need(set().union(*(set(product(x, z)) for x, z in cover)) == graph, 'cover')
    lib.need(all(edge in graph for edge in witness), 'missing witness edge')
    lib.need(all((a, z) not in graph or (x, c) not in graph
                 for (a, c), (x, z) in combinations(witness, 2)), 'incompatible edges')
    star = lib.padding_star(cover)
    lib.need(low[lower:] == [cover[star]] * (len(labels) - lower), 'padding')
    left, right = cover[star]
    center = (0, left[0]) if len(left) == 1 else (2, right[0])
    low_cut = [center] + [(1, label) for i, label in enumerate(labels[:lower]) if i != star]
    low_paths = [(a, label, c) for (a, c), label in zip(witness, labels)]
    low_rows = lib.check_table(low, labels, graph, low_paths, low_cut)

    expected, paired = lib.stars(graph, cut, matching, len(labels))
    lib.need(high == expected and set(paired) == set(matching), 'cover stars')
    high_paths = [(a, label, c) for (a, c), label in zip(paired, labels)]
    high_cut = [(2 * side, vertex) for side, vertex in cut]
    high_rows = lib.check_table(high, labels, graph, high_paths, high_cut)
    return dict(split_min=lower, split_max=upper, low_rows=low_rows, high_rows=high_rows)


def time_leipzig(lib, archived, runs):
    reports = {}
    lib.need([case['rule'] for case in archived] == list(lib.INPUTS), 'unexpected rule roster')
    for case in archived:
        rule = case['rule']
        ab, bc = lib.inputs(rule)
        ids = lib.domains(ab, bc)
        graph, labels = lib.interface(ab, bc)
        build, check, full_build, full_check = [], [], [], []
        for _ in range(runs):
            certificate, elapsed = timed(build_view, lib, graph, labels)
            build.append(elapsed)
            result, elapsed = timed(check_view, lib, graph, labels, certificate)
            check.append(elapsed)
            full, elapsed = timed(lib.build, ab, bc)
            full_build.append(elapsed)
            summary, elapsed = timed(lib.verify, ab, bc, full, ids)
            full_check.append(elapsed)
        for key in result:
            lib.need(result[key] == case['summary'][key] == summary[key], 'archived guarantee mismatch')
        payload = encode(certificate)
        lib.need(check_view(lib, graph, labels, json.loads(payload)) == result, 'serialized certificate')
        reports[rule] = dict(
            view_build_seconds=build, view_check_seconds=check,
            view_build_median=statistics.median(build), view_check_median=statistics.median(check),
            view_certificate_json_bytes=len(payload),
            view_certificate_gzip_bytes=len(gzip.compress(payload, compresslevel=9, mtime=0)),
            full_build_seconds=full_build, full_verify_seconds=full_check, guarantees=result,
        )
    return reports


def prepare_week(lib, record):
    cells, groups, _ = lib.replay_join(record['pairs'])
    forced = {fiber[0] for fiber in groups.values() if len(fiber) == 1}
    return cells, groups, forced, lib.upper_value(cells, record['upper'])


def time_weekly(lib, runs):
    reports = {}
    for source in lib.SOURCE_NAMES:
        records = lib.read(lib.path(source, 'inputs'))['weeks']
        cases = lib.read(lib.path(source, 'cases'))['weeks']
        for week, case in cases.items():
            if case['kind'] != 'disjunction':
                continue
            prep, check = [], []
            for _ in range(runs):
                (cells, groups, forced, upper), elapsed = timed(prepare_week, lib, records[week])
                prep.append(elapsed)
                _, elapsed = timed(lib.check_disjunction, cells, groups, forced, upper, case['packings'])
                check.append(elapsed)
            reports[f'{source}/{week}'] = dict(
                candidate_rows=len(cells), k=upper, packings=len(case['packings']),
                case_json_bytes=len(encode(case)), prepare_seconds=prep, check_seconds=check,
                prepare_median=statistics.median(prep), check_median=statistics.median(check),
            )
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', type=Path, help='extracted replay/artifact directory')
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    sys.path.insert(0, str(args.artifact.resolve()))
    import leipzig_release
    import summary_certificates

    archived = json.loads(gzip.decompress(leipzig_release.RESULT.read_bytes()))
    results = dict(
        environment={'python': sys.version, 'platform': platform.platform()},
        runs=args.runs,
        leipzig=time_leipzig(leipzig_release, archived, args.runs),
        weekly=time_weekly(summary_certificates, args.runs),
    )
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
