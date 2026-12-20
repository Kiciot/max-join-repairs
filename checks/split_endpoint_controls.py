"""Replay two split releases beyond the catalog-specific certificate format."""
from itertools import product
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
sys.path.insert(0, str(root.parent / "replay" / "artifact"))
import leipzig_release as lib
from release_costs import build_view, check_view


def main():
    square = set(product((0, 1), repeat=2))
    for name, graph in [("square", square), ("square and independent edge", square | {(2, 2)})]:
        labels = [0, 1]
        witness = build_view(lib, graph, labels)
        summary = check_view(lib, graph, labels, witness)
        assert (summary["split_min"], summary["split_max"]) == (2, 2)
        wrong = dict(witness, lower=1)
        try:
            check_view(lib, graph, labels, wrong)
        except ValueError:
            pass
        else:
            raise AssertionError("wrong lower endpoint accepted")
        print(f"{name}: exact interval [2,2], invalid lower endpoint rejected")


if __name__ == "__main__":
    main()
