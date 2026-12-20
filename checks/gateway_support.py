#!/usr/bin/env python3
"""Verify the U.S. gateway support proof with only the Python standard library.

Usage: python3 -I -S -B gateway_support.py [supports.json[.gz]]
The optional input is three arrays of two-column pairs in (carrier, origin),
(carrier, destination), (origin, destination) order. A JSON object with a
"supports" field is also accepted. Without an argument, the script attempts
../replay/artifact/air-routes-gateways-input.json.gz and otherwise uses the
identical two-column supports included in gateway-support.json.gz. Counts in
an artifact input are discarded; no population or marginal count is used.
"""
import gzip
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent

def read(path):
    path = Path(path)
    with (gzip.open(path, 'rt') if path.suffix == '.gz' else path.open()) as f:
        return json.load(f)

def require(condition, message):
    if not condition:
        raise ValueError(message)

def main():
    cert = read(HERE / 'gateway-support.json.gz')
    if len(sys.argv) > 2:
        raise ValueError('provide at most one support file')
    if len(sys.argv) == 2:
        data = read(sys.argv[1])
        if isinstance(data, dict):
            data = data['supports']
        require(len(data) == 3 and all(len(row) == 2 for table in data for row in table), 'expected three two-column support tables')
    else:
        artifact = HERE.parent / 'replay/artifact/air-routes-gateways-input.json.gz'
        data = read(artifact)['10/United States'] if artifact.exists() else cert['supports']
    pairs = [set(tuple(row[:2]) for row in table) for table in data]
    require(len(pairs) == 3 and pairs == [set(map(tuple, table)) for table in cert['supports']], 'support tables differ from certificate')
    roles = [sorted({a for a,b in pairs[0]}), sorted({b for a,b in pairs[0]}), sorted({b for a,b in pairs[1]})]
    cells = [(a,b,c) for a,b,c in itertools.product(*roles) if (a,b) in pairs[0] and (a,c) in pairs[1] and (b,c) in pairs[2]]
    require(len(cells) == 604, 'unexpected candidate count')
    nodes = cert['proof_nodes']
    visited = set()
    def check_node(ids):
        key = ','.join(map(str, ids))
        if key in visited:
            return
        visited.add(key)
        require(key in nodes, 'missing node')
        node = nodes[key]
        rows = [cells[i] for i in ids]
        require(all(len({r[j] for r in rows}) == len(rows) for j in range(3)), 'not a matching')
        if 'leaf' in node:
            require(node == {'leaf':'done'} and len(rows) >= 4, 'only explicit four-row leaves are permitted')
            return
        j,a,b = node['fiber']
        require(j in range(3) and (a,b) in pairs[j], 'fiber absent from support')
        x,y = ((0,1),(0,2),(1,2))[j]
        group = [i for i,r in enumerate(cells) if (r[x],r[y]) == (a,b)]
        require(group and node['children'] == group, 'fiber branches incomplete')
        require(all(all(cells[i][d] != r[d] for d in range(3) for r in rows) for i in group), 'fiber intersects selected rows')
        for i in group:
            check_node(tuple(sorted(ids + (i,))))
    check_node(())
    require(visited == set(nodes), 'unreachable proof nodes')
    cover = [tuple(x) for x in cert['cover']]
    require(len(set(cover)) == 4 and all(j in range(3) for j,v in cover), 'bad cover')
    covered = {r for r in cells if any(r[j] == v for j,v in cover)}
    require(len(covered) == cert['covered_count'] == 251, 'incorrect covered count')
    for (x,y), support in zip(((0,1),(0,2),(1,2)), pairs):
        require({(r[x],r[y]) for r in covered} == support, 'covered table does not preserve supports')
    def packing(rows, universe, expected):
        rows = list(map(tuple, rows))
        require(len(rows) == expected and set(rows) <= universe, 'packing membership or size')
        require(all(len({r[j] for r in rows}) == expected for j in range(3)), 'packing repeats role')
    packing(cert['covered_packing'], covered, 4)
    packing(cert['full_packing'], set(cells), 10)
    require(min(map(len, roles)) == 10, 'dimension upper bound')
    print('Verified support-only minimum 4, maximum 10; 251-row witness has matching number 4.')
    print('Four-row lower bound: %d proof nodes; no population or marginal counts used.' % len(visited))

if __name__ == '__main__':
    main()
