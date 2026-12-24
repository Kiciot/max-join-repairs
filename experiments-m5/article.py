"""Regenerate the article measurements from archived trial logs, using the standard library."""
import json
import math
import os
import sys
from pathlib import Path
from statistics import median

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
os.environ.update(M5_OUT=str(here / "raw"), M5_WORK=str(here))
from summarize import aggregate, read, digest, LEIPZIG, SCALE, REAL

d = aggregate()
assert d == read("results"), "Trial aggregates disagree with results.json"
v = read("verified")
assert v["results_sha256"] == digest(here / "raw/results.json")
assert d["host"]["zip_sha256"] == digest(here.parent / "inputs/experiments.zip")
f, b = d["flow"], d["baseline"]
lines = ["# Measurements for Section 9", "",
         "Medians in milliseconds, except for weekly totals in seconds. TO denotes a timeout. "
         "For Leipzig timeouts, the last in-budget bounds come from separate progress logs.", ""]

def table(title, headers, rows):
    lines.extend(["## " + title, ""])
    def row(fields):
        assert len(fields) == len(headers)
        lines.append("| " + " | ".join(str(x) for x in fields) + " |")
    row(headers)
    row(["---"] * len(headers))
    for fields in rows:
        row(fields)
    lines.append("")

def fmt(t):
    return f"{t:,.2f}"

cols = ["Original", "+3 words", "+2 words"]
def interval(a, z):
    return f"[{a:,}, {z:,}]"

rows = []
for label, name in zip(cols, LEIPZIG):
    s = v["simple"][name]
    r = d["release"][name]
    assert s["interval"] == [r["split_min"], r["split_max"]]
    rows.append([label,s["active"],s["outer"],f[name]["witnesses"],f[name]["optimum"],
                 interval(*s["interval"]),fmt(r["build_ms"]),fmt(r["check_ms"]),r["gzip_bytes"]])
table("Table 3 and endpoint certificates", ["Rule","Labels","Pairs","Witnesses","Optimum","Range",
                                          "Build","Check","Gzip bytes"],rows)

def baseline(case, method):
    run = b[case][method]
    if run["status"] == "ok":
        return fmt(run["elapsed_ms"])
    diag = logs.get((case, method))
    if not diag or not diag["snapshot"]:
        return "TO"
    progress = diag["snapshot"]
    assert 0 <= progress["at_s"] <= 60
    if progress["upper"] is None:
        return "TO"
    ub = math.floor(progress["upper"])
    lb = progress["lower"]
    return "≤ " + format(ub,",") if lb is None else interval(math.ceil(lb),ub)

logs = {(r["case"],r["method"]):r for r in d["guarded_screens"]}
rows = [[label] + [fmt(f[c][m]["elapsed_ms"]) for c in LEIPZIG]
        for m,label in [("cpp","C++17 flow and repair"),("python","Python flow and repair")]]
for method in ["edge","path","clique","witness","rc2","ihs"]:
    rows.append([method]+[baseline(c,method) for c in LEIPZIG])
for m in ("build","flow","extract_repair"):
    rows.append(["Python phase, "+m]+[fmt(d["phase_ms"][c][m]) for c in LEIPZIG])
table("Table 4",["Method"]+cols,rows)
lp = [b[c][m]["elapsed_ms"] for c in LEIPZIG for m in ("edge","path")]
lines.extend([f"The two LPs span {fmt(min(lp))}–{fmt(max(lp))} ms. Unreduced RC2 took "
              + baseline(LEIPZIG[0],"raw_rc2")+" ms on Original.", ""])
rows = []
for name in REAL + SCALE:
    r = f[name]
    sql, py = r["sql_cpp"], r["python"]
    rows.append([name,r["facts"],r["witnesses"],r["optimum"],fmt(sql["elapsed_ms"]),
                 fmt(py["elapsed_ms"]),fmt(r["python_over_sql_cpp"])+"×",fmt(sql["check_ms"]),
                 baseline(name,"edge") if name in b else "—"])
table("Table 5 and the smaller control", ["Instance","Facts","Witnesses","Optimum","SQL + C++",
      "Python","Ratio","SQL + C++ check","Edge LP"], rows)
table("Table 6 and the k = 4 control",["k","Bindings","Stream","Reuse","DuckDB"],
      [[k,r["bindings"]]+[fmt(r[m]["elapsed_ms"]) for m in ("stream","reuse","sql")]
       for k,r in d["stress"].items()])
w = d["weekly"]
wk = v["weekly"]
rel = read("release")["weekly"].values()
for phase in ("check","prepare"):
    assert all(median(r[phase+"_seconds"])==r[phase+"_median"] for r in rel)
assert len(rel) == w["counts"]["support_disjunction"]
assert wk["support_exact"] == w["counts"]["support_forced"] + len(rel)
table("Table 7 and weekly proof times", ["Weeks","Forced","Exact","Exact among ambiguous",
      "Generate (s)","Check (s)","Replay (s)","End to end (s)","Gzip bytes"],
      [[wk["weeks"],w["counts"]["support_forced"],wk["support_exact"],
        str(wk["ambiguous_exact"])+"/"+str(wk["ambiguous"])]+
       [format(w[k],".3f") for k in ("generation_s","verification_s","replay_process_s","end_to_end_s")]+
       [w["proof_bytes"]]])
table("Table 8",["Method","Certified","Attempts","Time","Retry nodes"],
      [[m,r["certified"],r["attempts"],fmt(r["elapsed_ms"]),
        ", ".join(str(t["nodes"]) for t in r["retries"]) or "—"] for m,r in d["joint"].items()])
def solver(r,m):
    if m not in r:
        return "—"
    a = r[m]
    if a["status"] != "ok":
        return a["status"]
    return fmt(a["elapsed_ms" if m=="cuts" else "solve_ms"])
table("Dense margins in Section 9.4",["Instance","Simplex","IPM maximize","IPM minimize negative","Cuts"],
      [[n]+[solver(r,m) for m in ("simplex","ipm","ipm_min","cuts")] for n,r in d["dense"].items()])
report = "\n".join(lines)
if "--check" in sys.argv:
    assert report == (here / "TABLES.md").read_text(encoding="utf-8"), "Stale English tables"
print(report,end="")
