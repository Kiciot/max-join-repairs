"""Check the fixed-row-count specialization of the three-support reduction."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "replay" / "artifact"))
from fiber_bounds import from_supports
from quantified_supports import encode, satisfying_prefixes
from quantified_supports_check import compatible_tables, saturates_first_role


def main():
    literals = (-2, -1, 1, 2)
    bank = tuple(combinations(literals, 1)) + tuple(combinations(literals, 2))
    formulas = tables = 0
    for size in range(len(bank) + 1):
        for clauses in combinations(bank, size):
            for universals in range(3):
                pairs, target = encode(2, universals, clauses)
                rows, fibers = from_supports(pairs)
                population = len(pairs[0])
                assert population == len(rows) - universals
                possible = [t for t in compatible_tables(fibers) if len(t) == population]
                assert len(possible) == 2 ** universals
                outcomes = [saturates_first_role(t, target) for t in possible]
                truth = satisfying_prefixes(2, universals, clauses)
                assert sum(outcomes) == len(truth)
                assert all(outcomes) == (len(truth) == 2 ** universals)
                formulas += 1
                tables += len(possible)
    assert (formulas, tables) == (3072, 7168)
    print(f"{formulas} formulas and {tables} compatible tables at the published row count verified.")


if __name__ == "__main__":
    main()
