"""Check the base-relation realization in Theorem 6.1.

Use names for roles and a separate relation for each atom. The first
position of each atom is its key. All relations use set semantics.
The verification recomputes joins from facts, including the descendants.
"""
from itertools import product


def project(rows, keep):
    return {tuple(row[j] for j in keep) for row in rows}


def natural_join(atoms, db):
    # Join on common variables by indexing the next atom.
    envs, known = [dict()], set()
    for atom, facts in zip(atoms, db):
        shared = tuple(x for x in atom if x in known)
        buckets = {}
        for fact in facts:
            part = dict(zip(atom, fact))
            buckets.setdefault(tuple(part[x] for x in shared), []).append(part)
        envs = [dict(env, **part) for env in envs
                for part in buckets.get(tuple(env[x] for x in shared), ())]
        known.update(atom)
    return envs


def instantiate(rows, roots, groups, below):
    # Each group is a list of source-keyed atoms connected via children.
    atoms = [a for group in groups for a in group] + list(below)
    layouts = []
    for i, group in enumerate(groups):
        names = set(''.join(group))
        scope = tuple(x for x in roots if x in names)
        layouts.append((i, scope, names - set(roots)))
    assigned, db = {}, [set() for _ in atoms]
    for row in rows:
        env = dict.fromkeys(''.join(atoms), 'fixed')
        env.update(zip(roots, row))
        for i, scope, children in layouts:
            token = (i, tuple(env[x] for x in scope))
            for child in children:
                env[child] = token
        facts = [tuple(env[x] for x in atom) for atom in atoms]
        for rel, fact in zip(db, facts):
            rel.add(fact)
        assigned[row] = facts
    joined = natural_join(atoms, db)
    assert len(joined) == len(rows)
    assert {tuple(e[x] for x in roots) for e in joined} == rows
    return atoms, db, assigned


def check(case, n):
    name, roots, scope, groups, below = case
    r = len(scope)
    assert roots.startswith(scope) and r >= 2
    values = range(1, n+1)
    d = {(i,)*r for i in values}
    a = {(i,)*(r-1)+('*',) for i in values}
    base = {s[:j]+(0,)+s[j+1:] for s in d | a for j in range(r)}
    tail = list(product(values, repeat=len(roots)-r))
    high, low = [{s+t for s in base | extra for t in tail} for extra in (d, a)]
    assert len(high) == len(low) == (len(base)+n)*len(tail)
    for j in range(r):
        keep = [k for k in range(len(roots)) if k != j]
        assert project(high, keep) == project(low, keep)
    atoms, db, witnesses = instantiate(high, roots, groups, below)
    _, other, _ = instantiate(low, roots, groups, below)
    assert list(map(len, db)) == list(map(len, other))

    # Install all n diagonal witnesses and complete every remaining block.
    chosen = [dict() for _ in db]
    for i in values:
        for policy, fact in zip(chosen, witnesses[(i,)*len(roots)]):
            assert policy.setdefault(fact[0], fact) == fact
    for policy, facts in zip(chosen, db):
        for fact in sorted(facts, key=repr):
            policy.setdefault(fact[0], fact)
        assert set(policy) == {fact[0] for fact in facts}
    realized = natural_join(atoms, [set(p.values()) for p in chosen])
    packed = {tuple(e[x] for x in roots) for e in realized}
    assert {(i,)*len(roots) for i in values} <= packed
    assert all(len({row[j] for row in packed}) == len(realized)
               for j in range(len(roots)))
    cover = {(j, 0) for j in range(r)} | {(r-1, '*')}
    assert all(cover.intersection(enumerate(s)) for s in low)
    if name == 'reciprocal':
        # The article's example also has exact optima.
        assert d | {(0, '*')} <= high and len(project(high, [0])) == n+1
        assert {(1, '*'), (2, 0), (0, 3)} <= low and len(cover) == 3
    return name, len(high), tuple(map(len, db))


CASES = [
    ('reciprocal', 'xy', 'xy', [['xy'], ['yx']], []),
    ('split', 'xyz', 'xy', [['xy'], ['yx'], ['yz'], ['zy']], []),
    ('joint', 'xyz', 'xyz', [['xy'], ['yxz'], ['zy']], []),
    # Natural root path x--y--z. The missing scope xz is a nonlocal group.
    ('nonlocal', 'xzy', 'xz',
     [['xy'], ['yx'], ['yz'], ['zy'], ['xu', 'zuv', 'zv']], ['uh', 'hk', 'k', 'v']),
    # Four source positions. No single atom tests all four.
    ('chain', 'xyzw', 'xyzw',
     [['xy'], ['yx'], ['yz'], ['zy'], ['zw'], ['wz'],
      ['xu', 'yuv', 'zvt', 'wt']], ['uk', 'k', 'v', 't']),
]

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for n in (6, 8, 12):
        for case in CASES:
            name, count, sizes = check(case, n)
            print(f'{name}: n={n}, rows per join={count}, facts per relation={sizes}')
    print('All projection, cardinality, repair and cover checks passed.')
