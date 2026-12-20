#!/usr/bin/env python3
"""Verify the fixed-population gateway matching certificate using the standard library."""
import argparse
import gzip
import itertools
import json
from pathlib import Path
HERE = Path(__file__).resolve().parent

def read(p):
    p = Path(p)
    with gzip.open(p, 'rt') if p.suffix == '.gz' else p.open() as f:
        return json.load(f)

def require(v, msg):
    if not v:
        raise ValueError(msg)

def row_indices(mask):
    while mask:
        b = mask & -mask
        mask -= b
        yield (b.bit_length() - 1)

def row_mask(items):
    m = 0
    for i in items:
        m |= 1 << i
    return m

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--artifact', type=Path, default=HERE.parent / 'replay/artifact')
    parser.add_argument('--release', type=Path)
    args = parser.parse_args()
    support_certificate = read(HERE / 'gateway-support.json.gz')
    cert = read(HERE / 'gateway-population.json.gz')
    raw = read(args.artifact / 'air-routes-gateways-input.json.gz')['10/United States'] if not args.release else None
    if args.release:
        release = read(args.release)
        require(set(release) == {'supports', 'population'} and release['population'] == 284, 'invalid release')
        require(len(release['supports']) == 3 and all((len(r) == 2 for t in release['supports'] for r in t)), 'invalid supports')
        raw = [[list(r) + [1] for r in t] for t in release['supports']]
    else:
        require(len(raw) == 3 and all((len(r) == 3 and type(r[2]) is int and (r[2] > 0) for t in raw for r in t)), 'invalid positive input')
    if not args.release:
        require(all((sum((r[2] for r in t)) == 284 for t in raw)), 'population mismatch')
    pairs = [{tuple(r[:2]) for r in t} for t in raw]
    require(all((len(p) == len(t) for p, t in zip(pairs, raw))) and pairs == [set(map(tuple, t)) for t in support_certificate['supports']], 'support mismatch')
    roles = [sorted({a for a, b in pairs[0]}), sorted({b for a, b in pairs[0]}), sorted({b for a, b in pairs[1]})]
    pair_columns = ((0, 1), (0, 2), (1, 2))
    cells = [r for r in itertools.product(*roles) if (r[0], r[1]) in pairs[0] and (r[0], r[2]) in pairs[1] and ((r[1], r[2]) in pairs[2])]
    require(len(cells) == 604, 'candidate count')
    full = (1 << len(cells)) - 1
    fibers = [row_mask((i for i, r in enumerate(cells) if (r[x], r[y]) == v)) for (x, y), p in zip(pair_columns, pairs) for v in sorted(p)]
    disjoint_rows = [row_mask((i for i, s in enumerate(cells) if all((a != b for a, b in zip(r, s))))) for r in cells]

    def index(i):
        require(type(i) is int and 0 <= i < len(cells), 'bad row index')
        return i

    def match(q, n):
        require(isinstance(q, list) and len(q) == n and (len(set(q)) == n), 'bad matching size')
        for i in q:
            index(i)
        require(all((disjoint_rows[i] >> j & 1 for i, j in itertools.combinations(q, 2))), 'not a matching')

    def fiber(i):
        require(type(i) is int and 0 <= i < len(fibers), 'bad fiber index')
        return fibers[i]
    nodes = support_certificate['proof_nodes']
    visited = set()
    roots = set()

    def tree(chosen):
        key = ','.join(map(str, chosen))
        if key in visited:
            return
        visited.add(key)
        require(key in nodes, 'missing support node')
        n = nodes[key]
        match(list(chosen), len(chosen))
        if 'leaf' in n:
            require(n == {'leaf': 'done'} and len(chosen) == 4, 'bad support leaf')
            roots.add(key)
            return
        j, a, b = n['fiber']
        require(type(j) is int and j in range(3) and ((a, b) in pairs[j]), 'bad support fiber')
        x, y = pair_columns[j]
        group = [i for i, r in enumerate(cells) if (r[x], r[y]) == (a, b)]
        require(group and n['children'] == group and all((all((disjoint_rows[i] >> v & 1 for v in chosen)) for i in group)), 'incomplete support branches')
        for i in group:
            tree(tuple(sorted(chosen + (i,))))
    tree(())
    require(visited == set(nodes), 'unreachable support nodes')
    require(cert['population'] == 284 and set(cert['roots']) == roots, 'population roots mismatch')
    count = 0

    def proof(node, mandatory, allowed):
        nonlocal count
        count += 1
        for step in node['steps']:
            if step[0] == 'unit':
                require(len(step) == 3, 'bad unit')
                positive_fiber = fiber(step[1])
                row_index = index(step[2])
                require(positive_fiber & allowed == 1 << row_index, 'invalid unit')
                mandatory |= 1 << row_index
            elif step[0] == 'quad':
                packing = step[1:]
                match(packing, 4)
                require(all((mandatory >> row_index & 1 for row_index in packing)), 'quad not mandatory')
                exclusions = full
                for row_index in packing:
                    exclusions &= disjoint_rows[row_index]
                allowed &= ~exclusions
            else:
                raise ValueError('unknown step')
        end = node['end']
        reason = end[0]
        if reason == 'capacity':
            require(len(end) == 1 and allowed.bit_count() < 284, 'bad capacity')
        elif reason == 'forced':
            require(len(end) == 1 and mandatory & ~allowed, 'bad forced')
        elif reason == 'empty':
            require(len(end) == 2 and (not fiber(end[1]) & allowed), 'bad empty')
        elif reason == 'disjoint':
            require(len(end) == 2 and isinstance(end[1], list), 'bad packing')
            already_charged = 0
            for packing in end[1]:
                match(packing, 5)
                packing_mask = row_mask(packing)
                require(packing_mask & allowed == packing_mask and (not packing_mask & already_charged), 'packing overlap or absent row')
                already_charged |= packing_mask
            require(allowed.bit_count() - len(end[1]) < 284, 'insufficient disjoint packings')
        elif reason == 'fiber':
            require(len(end) == 3, 'bad fiber branch')
            positive_fiber = fiber(end[1])
            group = positive_fiber & allowed
            children = end[2]
            require(group and isinstance(children, dict) and (set(children) == {str(row_index) for row_index in row_indices(group)}), 'incomplete fiber branch')
            for row_index in row_indices(group):
                proof(children[str(row_index)], mandatory | 1 << row_index, allowed)
        elif reason == 'omit':
            require(len(end) == 3, 'bad omit branch')
            packing = end[1]
            match(packing, 5)
            packing_mask = row_mask(packing)
            require(packing_mask & allowed == packing_mask, 'omit pack absent')
            group = packing_mask & ~mandatory
            children = end[2]
            require(isinstance(children, dict) and set(children) == {str(row_index) for row_index in row_indices(group)}, 'incomplete omit branch')
            for row_index in row_indices(group):
                proof(children[str(row_index)], mandatory, allowed & ~(1 << row_index))
        else:
            raise ValueError('unknown end')
    for key, node in cert['roots'].items():
        proof(node, row_mask(map(int, key.split(','))), full)
    cover = [[0, 24], [0, 3029], [0, 5209], [1, 3682], [2, 3682]]
    require(len(cover) == 5 and all((type(j) is int and j in range(3) for j, v in cover)), 'bad cover')
    allowed = {i for i, r in enumerate(cells) if any((r[j] == v for j, v in cover))}
    core = set()
    for f in sorted(fibers, key=int.bit_count):
        if not any((f >> i & 1 for i in core)):
            choices = [i for i in row_indices(f) if i in allowed]
            require(choices, 'cover misses fiber')
            core.add(choices[0])
    highrows = [tuple(r) for r in support_certificate['full_packing']]
    lookup = {r: i for i, r in enumerate(cells)}
    high = {lookup[r] for r in highrows}
    match(sorted(high), 10)
    require(len(core | high) <= 284 <= len(allowed) and min(map(len, roles)) == 10, 'witness size')
    table = core | set(sorted(allowed - core)[:284 - len(core)])
    require(len(table) == 284 and all((any((f >> i & 1 for i in table)) for f in fibers)), 'low witness')
    for i in sorted(high - table):
        removable = table - core - high
        require(removable, 'exchange failed')
        table.remove(min(removable))
        table.add(i)
        require(len(table) == 284 and all((any((f >> j & 1 for j in table)) for f in fibers)), 'exchange support failure')
    require(high <= table, 'high witness')
    print('Verified population 284: matching minimum 5, maximum 10; %d roots, %d proof nodes.' % (len(roots), count))
if __name__ == '__main__':
    main()
