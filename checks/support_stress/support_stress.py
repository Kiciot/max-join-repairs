#!/usr/bin/env python3
"""Independent support-construction experiment; not the manuscript's compiler.

All relations are sets, all keys are their first attribute.  The fixed query is
R(x,y), S(y,x), T(y,z), U(z,y), E(x,y,u), F(y,u,v), G(y,v,w), H(y,w).
The local join E join F join G join H has a join tree rooted at output {x,y}.
The benchmark changes local multiplicity k while holding all root supports fixed.
"""
from __future__ import annotations

import argparse
import csv
import gc
import json
import os
import platform
import random
import statistics
import sys
import time
import tracemalloc
from collections import defaultdict, deque
from datetime import datetime, timezone
from pathlib import Path


RELATIONS = ("R", "S", "T", "U", "E", "F", "G", "H")


def make_instance(n: int, k: int, seed: int):
    assert n >= 16 and n % 4 == 0 and k >= 1
    xy = {(i, (i + d) % n) for i in range(n) for d in (0, 1, 5)}
    xy_core = xy | {(i, (i + 11) % n) for i in range(n)}
    yz = set()
    for y in range(n):
        if y < n // 2:
            yz.update((y, (y + d) % (n // 4)) for d in (0, 1, 5))
        else:
            j = y - n // 2
            yz.update((y, n // 4 + (j + d) % (3 * n // 4))
                      for d in (0, n // 4, n // 2))
    data = {"R": sorted(xy_core), "S": sorted((y, x) for x, y in xy_core),
            "T": sorted(yz), "U": sorted((z, y) for y, z in yz),
            "E": [], "F": [], "G": [], "H": []}
    # Tokens are globally distinct across role u/v/w and across root edges.
    for e, (x, y) in enumerate(sorted(xy)):
        base = e * 3 * k
        us = range(base, base + k)
        vs = range(base + k, base + 2 * k)
        ws = range(base + 2 * k, base + 3 * k)
        data["E"].extend((x, y, u) for u in us)
        data["F"].extend((y, u, v) for u in us for v in vs)
        data["G"].extend((y, v, w) for v in vs for w in ws)
        data["H"].extend((y, w) for w in ws)
    rng = random.Random(seed + k)
    for name in RELATIONS:
        rng.shuffle(data[name])
    return data, xy, yz


def streaming_join(data):
    """Stream all full bindings; retain only supports and one preimage each.

    Includes its own hash indexes. It never materializes the full join result.
    """
    f_index = defaultdict(list)
    for y, u, v in data["F"]:
        f_index[y, u].append(v)
    g_index = defaultdict(list)
    for y, v, w in data["G"]:
        g_index[y, v].append(w)
    h_values = set(data["H"])
    outputs = {}
    bindings = 0
    for x, y, u in data["E"]:
        for v in f_index.get((y, u), ()):
            for w in g_index.get((y, v), ()):
                if (y, w) in h_values:
                    bindings += 1
                    key = (x, y)
                    if key not in outputs:
                        outputs[key] = (x, y, u, v, w)
    return outputs, bindings


def separator_reuse(data):
    """One scan per relation, saving one valid suffix per separator tuple."""
    h_values = set(data["H"])
    suffix_w = {}
    for y, v, w in data["G"]:
        if (y, w) in h_values and (y, v) not in suffix_w:
            suffix_w[y, v] = w
    suffix_vw = {}
    for y, u, v in data["F"]:
        if (y, v) in suffix_w and (y, u) not in suffix_vw:
            suffix_vw[y, u] = (v, suffix_w[y, v])
    outputs = {}
    for x, y, u in data["E"]:
        if (y, u) in suffix_vw and (x, y) not in outputs:
            v, w = suffix_vw[y, u]
            outputs[x, y] = (x, y, u, v, w)
    return outputs, None


class Dinic:
    def __init__(self, size):
        self.graph = [[] for _ in range(size)]

    def add(self, a, b, cap):
        forward = [b, len(self.graph[b]), cap, cap]
        reverse = [a, len(self.graph[a]), 0, 0]
        self.graph[a].append(forward)
        self.graph[b].append(reverse)
        return forward

    def solve(self, source, sink):
        total = 0
        while True:
            level = [-1] * len(self.graph)
            level[source] = 0
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v, _, cap, _ in self.graph[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        queue.append(v)
            if level[sink] < 0:
                return total
            cursor = [0] * len(self.graph)

            def push(u, limit):
                if u == sink:
                    return limit
                while cursor[u] < len(self.graph[u]):
                    edge = self.graph[u][cursor[u]]
                    v, reverse, cap, _ = edge
                    if cap and level[v] == level[u] + 1:
                        amount = push(v, min(limit, cap))
                        if amount:
                            edge[2] -= amount
                            self.graph[v][reverse][2] += amount
                            return amount
                    cursor[u] += 1
                return 0

            while True:
                amount = push(source, 10 ** 12)
                if not amount:
                    break
                total += amount


def root_flow(n, xy, yz):
    """Includes network construction and path extraction, not support building."""
    source, sink = 6 * n, 6 * n + 1
    network = Dinic(6 * n + 2)
    for role in range(3):
        for value in range(n):
            index = 2 * (role * n + value)
            network.add(index, index + 1, 1)
    capacity = n + 1
    for x in range(n):
        network.add(source, 2 * x, capacity)
    for z in range(n):
        network.add(2 * (2 * n + z) + 1, sink, capacity)
    xy_arcs = {}
    yz_arcs = {}
    for x, y in sorted(xy):
        xy_arcs[x, y] = network.add(2 * x + 1, 2 * (n + y), capacity)
    for y, z in sorted(yz):
        yz_arcs[y, z] = network.add(2 * (n + y) + 1, 2 * (2 * n + z), capacity)
    optimum = network.solve(source, sink)
    chosen_yz = {y: z for (y, z), edge in yz_arcs.items() if edge[3] - edge[2]}
    paths = [(x, y, chosen_yz[y]) for (x, y), edge in xy_arcs.items()
             if edge[3] - edge[2]]
    assert len(paths) == optimum
    return optimum, paths


def make_repair(data, outputs, paths):
    """Choose path facts and fill every remaining nonempty key block."""
    repair = {name: {} for name in RELATIONS}

    def put(name, fact):
        old = repair[name].get(fact[0])
        assert old is None or old == fact
        repair[name][fact[0]] = fact

    for x, y, z in paths:
        _, _, u, v, w = outputs[x, y]
        for name, fact in (("R", (x, y)), ("S", (y, x)), ("T", (y, z)),
                           ("U", (z, y)), ("E", (x, y, u)),
                           ("F", (y, u, v)), ("G", (y, v, w)), ("H", (y, w))):
            put(name, fact)
    for name, facts in data.items():
        for fact in facts:
            repair[name].setdefault(fact[0], fact)
    return repair


def validate_preimages(data, outputs, expected_xy):
    assert set(outputs) == expected_xy
    memberships = {name: set(data[name]) for name in ("E", "F", "G", "H")}
    for (x, y), (_, _, u, v, w) in outputs.items():
        assert (x, y, u) in memberships["E"]
        assert (y, u, v) in memberships["F"]
        assert (y, v, w) in memberships["G"]
        assert (y, w) in memberships["H"]


def check_repair_and_cut(data, repair, n, claimed):
    """Independent lower/upper certificate checks, without join construction.

    Lower: scan input facts to check repair membership and maximality, then
    directly evaluate the eight atoms in the repaired instance.
    Upper: delete 24 left Z and 48 right Y vertices (for n=96), and check
    reachability in the SUPerset defined by R, S, projection(E), T, U.
    This upper-bound test does not trust either support-construction algorithm.
    """
    for name, facts in data.items():
        keys = set()
        seen_selected = set()
        for fact in facts:
            keys.add(fact[0])
            if repair[name].get(fact[0]) == fact:
                seen_selected.add(fact[0])
        assert set(repair[name]) == keys == seen_selected
    count = 0
    for x, (_, y) in repair["R"].items():
        if repair["S"].get(y) != (y, x) or y not in repair["T"]:
            continue
        z = repair["T"][y][1]
        if repair["U"].get(z) != (z, y):
            continue
        ef = repair["E"].get(x)
        ff = repair["F"].get(y)
        gf = repair["G"].get(y)
        hf = repair["H"].get(y)
        if ef is None or ff is None or gf is None or hf is None:
            continue
        if ef[:2] == (x, y) and ef[2] == ff[1] and ff[2] == gf[1] and gf[2] == hf[1]:
            count += 1
    xy_superset = (set(data["R"]) & {(x, y) for y, x in data["S"]}
                   & {(x, y) for x, y, _ in data["E"]})
    yz = set(data["T"]) & {(y, z) for z, y in data["U"]}
    removed = {("z", z) for z in range(n // 4)} | {("y", y) for y in range(n // 2, n)}
    adjacency = defaultdict(list)
    for x, y in xy_superset:
        adjacency["x", x].append(("y", y))
    for y, z in yz:
        adjacency["y", y].append(("z", z))
    queue = deque(("x", x) for x in range(n))
    reached = set(queue)
    while queue:
        vertex = queue.popleft()
        assert vertex[0] != "z", "The proposed cut leaves a full path"
        for target in adjacency[vertex]:
            if target not in removed and target not in reached:
                reached.add(target)
                queue.append(target)
    assert count == claimed == len(removed) == 3 * n // 4
    return {"repair_witnesses": count, "cut_size": len(removed),
            "membership_and_maximality": True, "cut_blocks_superset": True}


def timed(function, args, repeats):
    wall, cpu, result = [], [], None
    for _ in range(repeats):
        gc.collect()
        gc_enabled = gc.isenabled()
        gc.disable()
        start_wall = time.perf_counter_ns()
        start_cpu = time.process_time_ns()
        try:
            result = function(*args)
        finally:
            end_cpu = time.process_time_ns()
            end_wall = time.perf_counter_ns()
            if gc_enabled:
                gc.enable()
        wall.append((end_wall - start_wall) / 1e9)
        cpu.append((end_cpu - start_cpu) / 1e9)
    return result, wall, cpu


def measured_extra_peak(function, args):
    gc.collect()
    tracemalloc.start()
    result = function(*args)
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    del result
    return peak


def environment():
    cpu_model = "unavailable"
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                cpu_model = line.split(':', 1)[1].strip()
                break
    except OSError:
        pass
    return {"python": sys.version, "platform": platform.platform(),
            "cpu_model": cpu_model, "logical_cpus_visible": os.cpu_count(),
            "implementation": "independent standard-library Python; not author code",
            "timing": "perf_counter_ns, no tracemalloc during timed runs; GC disabled only within timings",
            "memory": "separate tracemalloc run, additional traced Python allocations excluding resident input",
            "timestamp_utc": datetime.now(timezone.utc).isoformat()}


def save(out_dir, config, env, results):
    out_dir.mkdir(parents=True, exist_ok=True)
    report = {"config": config, "environment": env, "results": results}
    (out_dir / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
    flat = []
    for row in results:
        flat.append({key: value for key, value in row.items()
                     if not isinstance(value, (dict, list))})
    if flat:
        with (out_dir / 'results.csv').open('w', newline='') as handle:
            writer = csv.DictWriter(handle, fieldnames=list(flat[0]))
            writer.writeheader()
            writer.writerows(flat)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--n', type=int, default=96)
    parser.add_argument('--levels', default='2,4,8,16,24,32')
    parser.add_argument('--repeats', type=int, default=5)
    parser.add_argument('--seed', type=int, default=20261129)
    parser.add_argument('--output', type=Path, default=Path(__file__).parent)
    parser.add_argument('--skip-memory', action='store_true')
    args = parser.parse_args()
    levels = [int(part) for part in args.levels.split(',')]
    config = {"n_per_root_role": args.n, "levels": levels, "repeats": args.repeats,
              "seed": args.seed, "query": "R(x,y),S(y,x),T(y,z),U(z,y),E(x,y,u),F(y,u,v),G(y,v,w),H(y,w); key first",
              "xy_offsets": [0, 1, 5], "extra_core_xy_offset": 11,
              "expected_optimum": 3 * args.n // 4,
              "support_timing_includes": "local index construction, full computation, support deduplication, one full preimage per support",
              "support_timing_excludes": "input generation, core support intersection, root flow, repair construction and validation",
              "flow_timing_includes": "network construction, max flow, path extraction",
              "verification_timing_includes": "full input scan for repair validity, direct repaired-query evaluation, independent projected-superset cut check"}
    env = environment()
    results = []
    print(json.dumps({"environment": env, "config": config}), flush=True)
    for k in levels:
        data, expected_xy, expected_yz = make_instance(args.n, k, args.seed)
        counts = {name: len(facts) for name, facts in data.items()}
        assert len(expected_xy) == 3 * args.n
        assert counts['E'] + counts['F'] + counts['G'] + counts['H'] == len(expected_xy) * (2*k*k + 2*k)
        print(f'k={k}: input={sum(counts.values())}, full_bindings={len(expected_xy)*k**3}; timing streamed join', flush=True)
        (naive, binding_count), naive_wall, naive_cpu = timed(streaming_join, (data,), args.repeats)
        assert binding_count == len(expected_xy) * k ** 3
        print(f'k={k}: streamed median={statistics.median(naive_wall):.6f}s; timing separator reuse', flush=True)
        (reuse, _), reuse_wall, reuse_cpu = timed(separator_reuse, (data,), args.repeats)
        validate_preimages(data, naive, expected_xy)
        validate_preimages(data, reuse, expected_xy)
        assert naive == reuse, 'Both scans must save the same first valid chain on this input order'
        xy_core = set(data['R']) & {(x,y) for y,x in data['S']}
        yz = set(data['T']) & {(y,z) for z,y in data['U']}
        supported_xy = set(reuse) & xy_core
        assert supported_xy == expected_xy and yz == expected_yz
        (optimum, paths), flow_wall, flow_cpu = timed(root_flow, (args.n, supported_xy, yz), args.repeats)
        repair = make_repair(data, reuse, paths)
        validation, verify_wall, verify_cpu = timed(check_repair_and_cut, (data, repair, args.n, optimum), args.repeats)
        naive_peak = reuse_peak = None
        if not args.skip_memory:
            print(f'k={k}: median reuse={statistics.median(reuse_wall):.6f}s; measuring additional peak allocations separately', flush=True)
            naive_peak = measured_extra_peak(streaming_join, (data,))
            reuse_peak = measured_extra_peak(separator_reuse, (data,))
        row = {"k": k, "input_facts": sum(counts.values()), "local_facts": sum(counts[t] for t in ('E','F','G','H')),
               "full_local_bindings": binding_count, "xy_supports": len(supported_xy), "yz_supports": len(yz),
               "role_vertices": 3*args.n, "maximum_count": optimum,
               "streaming_seconds_median": statistics.median(naive_wall),
               "separator_seconds_median": statistics.median(reuse_wall),
               "speedup": statistics.median(naive_wall)/statistics.median(reuse_wall),
               "flow_seconds_median": statistics.median(flow_wall),
               "verification_seconds_median": statistics.median(verify_wall),
               "streaming_extra_peak_bytes": naive_peak, "separator_extra_peak_bytes": reuse_peak,
               "relation_counts": counts, "streaming_seconds_runs": naive_wall, "separator_seconds_runs": reuse_wall,
               "flow_seconds_runs": flow_wall, "verification_seconds_runs": verify_wall,
               "streaming_cpu_seconds_runs": naive_cpu, "separator_cpu_seconds_runs": reuse_cpu,
               "flow_cpu_seconds_runs": flow_cpu, "verification_cpu_seconds_runs": verify_cpu,
               "validation": validation}
        results.append(row)
        save(args.output, config, env, results)
        print(json.dumps({key:value for key,value in row.items() if not isinstance(value,(dict,list))}), flush=True)
    print(f'Complete: {args.output / "results.json"}', flush=True)


if __name__ == '__main__':
    main()
