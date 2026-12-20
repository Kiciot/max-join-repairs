"""Recompute the six Table 7 rows from the archived wall-time observations."""

import csv
import json
from pathlib import Path
from statistics import median


ROOT = Path(__file__).resolve().parent
METHODS = ("streaming", "separator", "flow", "verification")


def main():
    with (ROOT / "results.json").open() as source:
        data = json.load(source)
    with (ROOT / "results.csv").open(newline="") as source:
        summary = list(csv.DictReader(source))
    levels = [row["k"] for row in data["results"]]
    if levels != data["config"]["levels"] or levels != [int(row["k"]) for row in summary]:
        raise ValueError("The configuration, observations and CSV summary list different levels.")

    print(" k   Local bindings      Stream       Reuse      Flow    Verify  (ms)")
    for row, flat in zip(data["results"], summary):
        k = row["k"]
        n = row["full_local_bindings"]
        cert = row["validation"]
        if (n != 288 * k**3 or row["xy_supports"] != 288 or row["yz_supports"] != 288
                or row["maximum_count"] != 72 or cert["repair_witnesses"] != 72
                or cert["cut_size"] != 72 or not cert["membership_and_maximality"]
                or not cert["cut_blocks_superset"]):
            raise ValueError(f"Unexpected input or certificate at k={k}.")
        times = []
        for method in METHODS:
            runs = row[f"{method}_seconds_runs"]
            if len(runs) != data["config"]["repeats"]:
                raise ValueError(f"Incomplete timing series for {method} at k={k}.")
            middle = median(runs)
            key = f"{method}_seconds_median"
            if middle != row[key] or middle != float(flat[key]):
                raise ValueError(f"Inconsistent median for {method} at k={k}.")
            times.append(1_000 * middle)
        stream, reuse, flow, verify = times
        print(f"{k:2} {n:16,} {stream:11,.2f} {reuse:11,.2f} {flow:9.2f} {verify:9.2f}")


if __name__ == "__main__":
    main()
