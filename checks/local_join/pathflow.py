"""Integral layered flow, and a checker written in terms of relations."""
from collections import defaultdict, deque


def solve_path(edges, singleton=None):
    """edges[i] contains the distinct permitted (layer i, layer i+1) pairs."""
    if not edges:
        values = sorted(set(singleton or ()))
        return [(v,) for v in values], [(0, v) for v in values]
    role_values = [set() for _ in range(len(edges) + 1)]
    for i, pairs in enumerate(edges):
        for a, b in pairs:
            role_values[i].add(a)
            role_values[i + 1].add(b)
    roles = [(i, v) for i, values in enumerate(role_values) for v in sorted(values)]
    number = {rv: j for j, rv in enumerate(roles)}
    source, sink = 2 * len(roles), 2 * len(roles) + 1
    neighbors = [[] for _ in range(sink + 1)]
    endpoint, residual = [], []
    def add(a, b, cap):
        edge = len(endpoint)
        endpoint.extend((b, a))
        residual.extend((cap, 0))
        neighbors[a].append(edge)
        neighbors[b].append(edge + 1)
        return edge
    upper = 1 + min(map(len, role_values))
    for j in range(len(roles)):
        add(2*j, 2*j+1, 1)
    starts = {v: add(source, 2*number[0, v], upper) for v in sorted(role_values[0])}
    end_layer = len(edges)
    for v in sorted(role_values[-1]):
        add(2*number[end_layer, v]+1, sink, upper)
    transitions = []
    for i, pairs in enumerate(edges):
        transitions.append([(a,b,add(2*number[i, a]+1, 2*number[i+1, b], upper))
                            for a,b in sorted(pairs)])
    while True:
        level = [-1] * len(neighbors)
        level[source] = 0
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for e in neighbors[u]:
                v = endpoint[e]
                if residual[e] and level[v] < 0:
                    level[v] = level[u]+1
                    queue.append(v)
        if level[sink] < 0:
            break
        cursor = [0] * len(neighbors)
        stack, route = [source], []
        while stack:
            u = stack[-1]
            if u == sink:
                for e in route:
                    residual[e] -= 1
                    residual[e^1] += 1
                stack, route = [source], []
                continue
            while cursor[u] < len(neighbors[u]):
                e = neighbors[u][cursor[u]]
                if residual[e] and level[endpoint[e]] == level[u]+1:
                    stack.append(endpoint[e])
                    route.append(e)
                    break
                cursor[u] += 1
            else:
                stack.pop()
                if route:
                    route.pop()
                    cursor[stack[-1]] += 1
    cut = [rv for j,rv in enumerate(roles) if level[2*j]>=0 and level[2*j+1]<0]
    following = [{a:b for a,b,e in layer if residual[e^1]} for layer in transitions]
    paths = []
    for v,e in starts.items():
        if residual[e^1]:
            path = [v]
            for nxt in following:
                path.append(nxt[path[-1]])
            paths.append(tuple(path))
    return paths, cut


def verifies_separator(edges, cut, singleton=None):
    blocked = set(map(tuple, cut))
    if not edges:
        return all((0,v) in blocked for v in singleton or ())
    reached = {a for a,b in edges[0] if (0,a) not in blocked}
    for i, layer in enumerate(edges, 1):
        reached = {b for a,b in layer if a in reached and (i,b) not in blocked}
    return not reached


def blocks(rows):
    result = defaultdict(set)
    for key, value in rows:
        result[key].add(value)
    return dict(result)


def directed_blocks(ab, bc, triples=None):
    result = [blocks(ab), blocks((c,b) for b,c in bc)]
    if triples is None:
        return result + [blocks((b,a) for a,b in ab), blocks(bc)]
    return result + [blocks((b,(a,c)) for a,b,c in triples)]


def make_repair(all_blocks, paths):
    repair = [{key:min(options) for key,options in table.items()} for table in all_blocks]
    for a,b,c in paths:
        repair[0][a], repair[1][c] = b,b
        if len(repair)==4:
            repair[2][b],repair[3][b]=a,c
        else:
            repair[2][b]=(a,c)
    return repair


def repair_count(all_blocks, repair):
    if len(all_blocks)!=len(repair):
        raise ValueError("missing relation")
    for table, chosen in zip(all_blocks, repair):
        if table.keys()!=chosen.keys() or any(v not in table[k] for k,v in chosen.items()):
            raise ValueError("not one input row per nonempty block")
    if len(repair)==4:
        central=((b,a,repair[3][b]) for b,a in repair[2].items() if b in repair[3])
    else:
        central=((b,a,c) for b,(a,c) in repair[2].items())
    return sum(repair[0].get(a)==b and repair[1].get(c)==b for b,a,c in central)


def check_split(ab,bc,repair,cut):
    tables=directed_blocks(ab,bc)
    # The four binary relations are supplied in reciprocal pairs on these workloads.
    return repair_count(tables,repair)==len(set(map(tuple,cut))) and verifies_separator([ab,bc],cut)


def projected(triples):
    return {(a,b) for a,b,c in triples}, {(b,c) for a,b,c in triples}


def raw_count(ab,bc):
    left=defaultdict(int)
    right=defaultdict(int)
    for a,b in ab: left[b]+=1
    for b,c in bc: right[b]+=1
    return sum(n*right[b] for b,n in left.items())


def greedy_split(ab,bc):
    left,right=blocks((b,a) for a,b in ab),blocks(bc)
    used_a,used_c=set(),set()
    paths=[]
    for b in sorted(left.keys() & right.keys()):
        a=next((v for v in sorted(left[b]) if v not in used_a),None)
        c=next((v for v in sorted(right[b]) if v not in used_c),None)
        if a is not None and c is not None:
            paths.append((a,b,c))
            used_a.add(a)
            used_c.add(c)
    return paths

