"""Replay the running example by selecting one fact per nonempty key block."""

from itertools import combinations, combinations_with_replacement, permutations, product

BITS = (0, 1)
CUBE = tuple(product(BITS, repeat=3))
EVEN = frozenset(row for row in CUBE if sum(row) % 2 == 0)
SECOND = frozenset({(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 1, 1)})
ALL_PAIRS = frozenset(product(BITS, repeat=2))


def key_choices(rows, key):
    blocks = {}
    for row in sorted(rows):
        blocks.setdefault(row[key], []).append(row)
    return [frozenset(selection) for selection in product(*blocks.values())]


def repairs(relations):
    names = list(relations)
    options = [key_choices(*relations[name]) for name in names]
    for selection in product(*options):
        yield dict(zip(names, selection))


def reverse_relations(rows):
    return {
        "A": ({(x, y) for x, y, z in rows}, 0),
        "D": ({(z, y) for x, y, z in rows}, 0),
    }


def split_witnesses(repair):
    return {
        (x, y, z) for x, y, z in CUBE
        if (x, y) in repair["A"] and (y, x) in repair["B"]
        and (y, z) in repair["C"] and (z, y) in repair["D"]
    }


def extended_witnesses(repair):
    return {
        (x, y, z, u, v)
        for x, y, z in split_witnesses(repair)
        for u, v in repair["H"] if (v,) in repair["K"]
        and (x, u) in repair["E"] and (y, u) in repair["F"]
    }


def joint_optimum(rows):
    relations = reverse_relations(rows)
    relations["T"] = (rows, 1)
    return max(
        sum((x, y) in repair["A"] and (z, y) in repair["D"]
            for x, y, z in repair["T"])
        for repair in repairs(relations)
    )


def check_rectangle_limit():
    """Test all four-label realizations of the off-diagonal graph in companion Section 5."""
    indices = range(4)
    edges = tuple((i, j) for i, j in product(indices, repeat=2) if i != j)
    edge_bits = {edge: 1 << pos for pos, edge in enumerate(edges)}
    full = (1 << len(edges)) - 1
    shores = [subset for k in range(1, 5) for subset in combinations(indices, k)]
    rectangles = [sum(edge_bits[e] for e in product(left, right))
                  for left in shores for right in shores if set(left).isdisjoint(right)]
    assert len(rectangles) == 50
    diagonal_matchings = [
        tuple(edge_bits[i, j] for i, j in enumerate(order))
        for order in permutations(indices) if all(i != j for i, j in enumerate(order))
    ]
    matches_with_labels = [choice for matching in diagonal_matchings
                           for choice in permutations(matching)]
    realizations = 0
    for labels in combinations_with_replacement(rectangles, 4):
        first, second, third, fourth = labels
        if first | second | third | fourth != full:
            continue
        realizations += 1
        assert any(all(edge & rect for edge, rect in zip(choice, labels))
                   for choice in matches_with_labels)
    assert realizations > 0

    def incompatible(family):
        return all((i, ell) not in edge_bits or (k, j) not in edge_bits
                   for (i, j), (k, ell) in combinations(family, 2))

    assert any(incompatible(family) for family in combinations(edges, 3))
    assert not any(incompatible(family) for family in combinations(edges, 4))
    print(f"Checked {realizations} four-rectangle covers up to label order. "
          "Every cover packs four and the largest incompatible edge set has size three.")


def check():
    split = reverse_relations(EVEN)
    split["B"] = ({(y, x) for x, y, z in EVEN}, 0)
    split["C"] = ({(y, z) for x, y, z in EVEN}, 0)
    assert all(rows == ALL_PAIRS for rows, key in split.values())
    diagonal = frozenset({(0, 0), (1, 1)})
    chosen = {name: diagonal for name in split}
    diagonal_rows = {(0, 0, 0), (1, 1, 1)}
    assert split_witnesses(chosen) == diagonal_rows
    split_counts = [len(split_witnesses(rep)) for rep in repairs(split)]
    assert max(split_counts) == 2 and joint_optimum(EVEN) == 1

    with_diagonal = EVEN | {(1, 1, 1)}
    for first, second in combinations(range(3), 2):
        original_pairs = {(row[first], row[second]) for row in EVEN}
        updated_pairs = {(row[first], row[second]) for row in with_diagonal}
        assert original_pairs == updated_pairs == ALL_PAIRS
    assert joint_optimum(with_diagonal) == 2

    links = {(0, "g"), (1, "g"), (1, "d")}
    extended = dict(split, E=(links, 0), F=(links, 0),
                    H=({("g", "p"), ("g", "q"), ("d", "r")}, 0),
                    K=({("p",), ("q",)}, 0))
    chosen.update(E={(0, "g"), (1, "g")}, F={(0, "g"), (1, "g")},
                  H={("g", "p"), ("d", "r")}, K={("p",), ("q",)})
    assert all(chosen[name] in key_choices(*relation)
               for name, relation in extended.items())
    assert extended_witnesses(chosen) == {(*row, "g", "p") for row in diagonal_rows}
    extended_counts = [len(extended_witnesses(rep)) for rep in repairs(extended)]
    assert max(extended_counts) == 2

    optima = set()
    compatible = 0
    for mask in range(1 << len(CUBE)):
        rows = {row for i, row in enumerate(CUBE) if mask & (1 << i)}
        if {(x, z) for x, y, z in rows} != ALL_PAIRS:
            continue
        if {y for x, y, z in rows} != set(BITS):
            continue
        compatible += 1
        optima.add(joint_optimum(rows))
    assert optima == {1, 2}
    assert len(EVEN) == len(SECOND) == 4 and joint_optimum(SECOND) == 2
    assert {(x, z) for x, y, z in SECOND} == ALL_PAIRS
    assert {y for x, y, z in SECOND} == set(BITS)
    print(f"Checked {len(split_counts)} split repairs, {len(extended_counts)} "
          f"extended repairs, and {compatible} view-compatible tables. "
          "Records: split 2, joint 1. Adding 111 to the joint table preserves "
          "all three pair projections and raises its maximum to 2. "
          "With only the outer pairs, active middle values and four rows "
          "disclosed, the joint maxima are 1 and 2.")


if __name__ == "__main__":
    check()
    check_rectangle_limit()
