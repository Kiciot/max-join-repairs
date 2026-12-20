#!/usr/bin/env python3
"""Summarize checked weekly results. Pass the artifact results directory."""
import argparse
import collections
import gzip
import json
from pathlib import Path


def read_json(directory, name):
    path = directory / name
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt') as stream:
        return json.load(stream)


def build_report(directory):
    fibers = read_json(directory, 'table-fibers.json')['sources']
    support_ranges = read_json(directory, 'support-ranges.json')
    bins = collections.defaultdict(collections.Counter)
    for source in ('delicious', 'lastfm'):
        inputs = read_json(directory, f'summary-certificates-{source}-inputs.json.gz')['weeks']
        proofs = read_json(directory, f'summary-certificates-{source}-proofs.json.gz')['weeks']
        for week, inputs_for_week in inputs.items():
            proof = proofs[week]
            pairs = inputs_for_week['pairs']
            observed = sum(row[2] for row in pairs[0])
            assert all(sum(row[2] for row in pair) == observed for pair in pairs)
            candidates = proof['candidates']
            excess = candidates - observed
            assert excess >= 0
            label = '0' if excess == 0 else '1–10' if excess <= 10 else '>10'
            support_forced = proof['support']['forced'] == candidates
            frequency_unique = fibers[source]['weeks'][week]['completions'] == 1
            support_exact = week not in support_ranges[source]['nontrivial_ranges']
            frequency_exact = len(proof['frequency']['packing']) == proof['upper']
            assert not support_forced or (frequency_unique and support_exact)
            values = {'weeks': True, 'support_table_forced': support_forced,
                      'support_table_nonunique': not support_forced,
                      'support_max_exact': support_exact,
                      'support_max_varies': not support_exact,
                      'frequency_table_unique': frequency_unique,
                      'frequency_table_nonunique': not frequency_unique,
                      'frequency_max_exact': frequency_exact}
            for key, value in values.items():
                bins[label][key] += value
    expected = {'weeks': 351, 'support_table_forced': 183,
                'support_max_exact': 348, 'frequency_table_unique': 336,
                'frequency_max_exact': 351}
    for key, count in expected.items():
        assert sum(row[key] for row in bins.values()) == count, key
    return {'definitions': {
        'actual': 'distinct observed triples; sum of one pair-frequency histogram',
        'join': 'natural join of the three positive pair supports',
        'excess': 'number of join candidates minus observed triples',
        'support_table_forced': 'every candidate is uniquely required by a positive pair',
        'support_table_nonunique': 'a nonessential candidate can be deleted from the full support join',
        'support_max_exact': 'archived support-range certificate proves one possible maximum',
        'frequency_table_unique': 'archived residual enumeration proves one histogram completion',
        'frequency_max_exact': 'archived forced-row packing size equals certified upper bound'},
        'bins': {label: dict(bins[label]) for label in ('0', '1–10', '>10')}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('results', type=Path, help='path to replay/artifact/results')
    args = parser.parse_args()
    print(json.dumps(build_report(args.results), indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
