"""Propose component switches using the published endpoint witnesses.
Lean checks the resulting tables, packings and cuts for every requested size.
"""
import json
import sys
from collections import Counter
from pathlib import Path


def propose(cert):
    q = len(cert["incompatible"])
    u = len(cert["outer_matching"])
    parent = {}

    def root(v):
        parent.setdefault(v, v)
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def connect(a, b):
        a, b = root(a), root(b)
        if a != b:
            parent[b] = a

    for xs, zs in cert["low"][:q]:
        for x in xs:
            connect((0, x), (1, zs[0]))
        for z in zs:
            connect((0, xs[0]), (1, z))
    components = sorted({root(v) for v in parent})
    number = {v: i for i, v in enumerate(components)}

    def group(factor):
        xs, _ = factor
        return number[root((0, xs[0]))]

    low = [group(r) for r in cert["low"][:q]]
    high = [group(r) for r in cert["high"][:u]]
    delta = Counter(high)
    delta.subtract(low)
    choices = {0: []}
    for comp, gain in sorted(delta.items()):
        if gain > 0:
            for value, selected in list(choices.items()):
                choices.setdefault(value + gain, selected + [comp])
    return dict(lowGroups=low, highGroups=high, switches=[choices[j] for j in range(u-q+1)])


def main():
    directory = Path(sys.argv[1])
    records = json.loads((directory / "leipzig-release.json").read_text())
    names = {"bib-mapped", "bib-prefix3", "bib-prefix2"}
    assert {r["rule"] for r in records} == names
    for cert in records:
        plan = propose(cert)
        (directory / (cert["rule"] + "-plan.json")).write_text(json.dumps(plan, separators=(",", ":")))


if __name__ == "__main__":
    main()
