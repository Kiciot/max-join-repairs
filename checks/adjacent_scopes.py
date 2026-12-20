"""Finite check of the graph-and-scope step in the adjacent-projection corollary."""
from itertools import combinations, permutations


def covered(scopes, views):
    return all(any(s <= v for v in views) for s in scopes)


def maximal_families(sets, chosen=()):
    yield chosen
    for i,s in enumerate(sets):
        if all(not (s <= t or t <= s) for t in chosen):
            yield from maximal_families(sets[i+1:], (*chosen,s))


def connected(vertices, edges):
    reached = {min(vertices)}
    for _ in vertices:
        for a,b in edges:
            if a in reached or b in reached:
                reached.update((a,b))
    return reached == vertices


def main():
    for n in range(1,5):
        vertices = set(range(n))
        subsets = [frozenset(row) for k in range(1,n+1) for row in combinations(range(n),k)]
        unary = [s for s in subsets if len(s)==1]
        pairs = [s for s in subsets if len(s)==2]
        orders = [(order, [frozenset(edge) for edge in zip(order,order[1:])] or unary)
                  for order in permutations(range(n))]
        families = [f for f in maximal_families(subsets) if covered(unary,f)]
        examined = passing = 0
        for size in range(len(pairs)+1):
            for edges in combinations(pairs,size):
                if not connected(vertices,edges):
                    continue
                is_path = len(edges)==n-1 and all(sum(x in e for e in edges)<=2 for x in vertices)
                for scopes in families:
                    if not covered(edges,scopes):
                        continue
                    examined += 1
                    expected = is_path and covered(scopes, [*edges,*unary])
                    matches = [order for order,views in orders if covered(scopes,views)]
                    assert bool(matches) == expected
                    if matches:
                        passing += 1
                        assert len(matches) == (1 if n==1 else 2)
                        assert matches[0] == tuple(reversed(matches[-1]))
                        for e in edges:
                            assert not covered(scopes,[s for s in [*unary,*pairs] if s!=e])
        print(n,'source variables;',examined,'maximal-scope/connected-graph combinations;',passing,'pass')


if __name__ == '__main__':
    main()
