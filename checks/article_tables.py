"""Recompute the Leipzig, residual-week and search comparisons from archived observations."""
from collections import Counter
from gzip import decompress
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
from statistics import median
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def leipzig(load):
    raw = load("maxsat-baseline.json")
    reduced = load("maxsat-baseline-reduced.json")
    require(raw["cap_s"] == reduced["cap_s"] == 10, "different time limits")
    rows = raw["rows"] + reduced["rows"]
    phases = json.loads((ROOT/"checks/flow_phases.json").read_text())
    require(phases["repeats"] == 9 and phases["warmups_per_case"] == 1, "phase protocol")
    releases = {entry["rule"]: entry for entry in load("leipzig-release.json.gz")}
    expected = [
        ("bib-mapped", 2161, 4965, 2153, 2142, 2153),
        ("bib-prefix3", 2200, 5672, 2168, 2109, 2169),
        ("bib-prefix2", 2248, 11014, 2188, 1979, 2191)]
    for idx, (case, active, pairs, v, lo, hi) in enumerate(expected):
        r = releases[case]
        s = r["summary"]
        actual = (len(r["active_dblp"]), s["actual"]["G"], len(r["full_paths"]),
                  len(r["incompatible"]), len(r["outer_matching"]))
        require(actual == (active, pairs, v, lo, hi), case)
        require((s["full"], s["split_min"], s["split_max"]) == (v, lo, hi), "endpoints")
        print(case, "labels, pairs, records, L, U", *actual)
        rs = [x for x in rows if x["case"] == case + "/split"]
        methods = {x["method"]: x for x in rs}
        require(len(rs) == len(methods) == 4, "baseline rows")
        results = []
        for name in ("specialized", "witness-mip", "rc2", "rc2-reduced"):
            item = methods[name]
            if item["wall_s"] is None:
                require(item['status'] == 'wall-timeout' and item['cutoff_s'] == 10, name)
                results.append("limit")
            else:
                score = item.get("validated", {}).get("count", item.get("value"))
                require(score == v, "different optimum")
                results.append(f"{1000*item['wall_s']:.2f}")
        print("  decoded wall ms, flow / MIP / RC2 / reduced RC2", *results)
        if idx == 0:
            require(results == ["23.01", "66.47", "1723.96", "521.24"], "original baseline")
            require(round(1000*methods["witness-mip"]["opt_s"],2)==22.90, "MIP optimization")
        else:
            require(results == [["32.68", "34.75"][idx-1]] + ["limit"]*3, "prefix baselines")
        timing = phases['cases'][case]
        samples = timing['samples_ns']
        require(len(samples) == phases['repeats'] and timing['count'] == v, "phase counts")
        keys = ["build", "flow", "extract_repair", "total"]
        for obs in samples:
            require(all(obs[k] > 0 for k in keys) and
                    sum(obs[k] for k in keys[:3]) == obs["total"], "bad phase trace")
        values = {k: median(a[k] for a in samples)/1e6 for k in keys}
        require(values == timing['median_ms'], "phase medians")
        print("  separate phase medians ms, build / flow / extraction+repair / total",
              *(f"{values[k]:.2f}" for k in keys))
        if idx == 2:
            low = r["low"]
            require((sum(len(x) for x,z in low),sum(len(z) for x,z in low)) == (2490,7503),
                    "lower construction sizes")
            require((s["actual"]["AB"],s["actual"]["BC"],s["actual"]["joined"]) ==
                    (3254,11810,29912), "enriched sizes")
            require(s["degrees"]["DBLP_to_ACM"]["multiple"]==361, "ACM ambiguity")


def weeks(load):
    tally = Counter()
    print("source, week, observed, extra, forced packing, best upper, type, #alternative packings")
    for source in ("lastfm", "delicious"):
        def data(kind):
            return load(f"summary-certificates-{source}-{kind}.json.gz")["weeks"]
        inp, proofs, residual = (data(k) for k in ("inputs","proofs","cases"))
        require(inp.keys()==proofs.keys(), "weekly input/proof mismatch")
        gaps = set()
        for week,p in sorted(proofs.items()):
            forced, upper = len(p["support"]["packing"]),p["upper"]
            if forced == upper:
                tally[source+"-forced"] += 1
                continue
            gaps.add(week)
            a = residual[week]
            n = sum(row[-1] for row in inp[week]["pairs"][0])
            extra = p["candidates"]-n
            require(p["support"]["forced_upper"] is not None and 1 <= upper-forced <= 3,
                    "missing forced bound")
            kind = a["kind"]
            tally[kind] += 1
            print(source,week,n,extra,forced,upper,kind,len(a.get("packings",[])))
        require(gaps == residual.keys(), "residual weeks")
    require(tally == {"lastfm-forced":68,"delicious-forced":276,
                      "disjunction":4,"alternative":3}, "weekly counts")
    print(dict(tally))


def connected_instance(case):
    n, d = case["n"],case["degree"]
    rng = random.Random(case["rng_seed"])
    pool = list(product(range(n), repeat=2))
    rows = sorted((x,y,z) for y in range(n) for x,z in rng.sample(pool,d))
    raw = json.dumps(rows,separators=(',',':')).encode()
    require(sha256(raw).hexdigest()==case["sha256"], "generated instance hash")
    by_value = {}
    for row in rows:
        for token in enumerate(row):
            by_value.setdefault(token,[]).append(row)
    pending = [rows[0]]
    reached = set()
    while pending:
        row = pending.pop()
        if row not in reached:
            reached.add(row)
            for token in enumerate(row):
                pending.extend(by_value.pop(token,[]))
    require(len(reached)==len(rows),"more than one component")


def search(load):
    obs = load("observed-experiment.json")
    require(obs["config"]["nodes_per_component"]==256, "rectangle budget")
    rect = {x["sha256"]: x for x in obs["large"]["cases"]}
    rows = load("packing-proofs.json")["suites"]["large"]["cases"]
    require(len(rows)==len(rect)==20 and set(rect)=={r["sha256"] for r in rows}, "pairing")
    require({(r["n"],r["degree"],r["seed"]) for r in rows}
            ==set(product([24,32],[4,6],range(5))), "design")
    samples = [[],[],[]]
    done = [set(),set(),set()]
    reruns = []
    for row in rows:
        connected_instance(row)
        key = row["sha256"]
        r = rect[key]["search"]["observed"]
        g, m = row["runs"]["greedy_256"], row["runs"]["mip_256"]
        require(row["rectangle_status"] == r["status"], "rectangle status")
        require(m['budget']==g['budget']==256, "row budget")
        require(row["mip"]["solver"]["status"]=="Optimal" and row['mip']['delivery_s']<8,
                "initial MIP failed")
        for i,(trial,t) in enumerate([(r,r["seconds"]),(g,row['greedy_s']+g["proof_s"]),
                                      (m,row['mip']['delivery_s']+m["proof_s"])]):
            require(trial["status"] in ("budget","certified"),"unknown outcome")
            samples[i].append(1000*t)
            if trial["status"]=="certified":
                done[i].add(key)
        if m["status"]=="budget":
            extra = row['runs']['mip_2048']
            require(extra['status']=="certified" and extra['budget']==2048, "incomplete retry")
            reruns.append(extra['nodes'])
    scores = [(len(s),round(median(a),2)) for s,a in zip(done,samples)]
    print("rectangle / greedy row / MIP row (proofs, all-attempt median ms)",scores)
    require(scores == [(9,450.30),(16,28.56),(18,172.11)], "attempt medians")
    require(done[0] <= done[1] & done[2], "solved sets")
    require(sorted(reruns)==[551,749],"retry counts")
    print("all 20 graphs connected, MIP retries",reruns)


def main():
    with ZipFile(ROOT/"inputs/experiments.zip") as archive:
        def load(name):
            b=archive.read("artifact/results/"+name)
            return json.loads(decompress(b) if name.endswith(".gz") else b)
        leipzig(load)
        weeks(load)
        search(load)


if __name__ == "__main__":
    main()
