"""Local projected joins with original witness rows, using a rooted join tree."""
from itertools import combinations, product


def rooted_join_tree(scopes, output):
    """Return parents in root-first order, or None if running intersection fails."""
    scopes = [frozenset(variables) for variables in (*scopes, output)]
    root = len(scopes) - 1
    # Each variable occurring k times contributes at most k-1 to the weight.
    # A tree attaining all these bounds has connected occurrences for every variable.
    pairs = combinations(range(len(scopes)), 2)
    edges = sorted(((len(scopes[i] & scopes[j]), i, j) for i, j in pairs), reverse=True)
    required = sum(map(len, scopes)) - len(set().union(*scopes))
    roots = list(range(len(scopes)))
    adjacency = [[] for _ in scopes]

    def find(node):
        while roots[node] != node:
            roots[node] = roots[roots[node]]
            node = roots[node]
        return node

    weight = 0
    for overlap, left, right in edges:
        a, b = find(left), find(right)
        if a == b:
            continue
        roots[a] = b
        weight += overlap
        adjacency[left].append(right)
        adjacency[right].append(left)
    if weight != required:
        return None

    parents = {root: None}
    for_node = [root]
    for node in for_node:
        for neighbor in adjacency[node]:
            if neighbor != parents[node]:
                parents[neighbor] = node
                for_node.append(neighbor)
    return parents, for_node


def evaluate(inputs, output):
    """Return (support-to-witness map, work counts) or None for a cyclic plan.

    Each input is (variables, rows, owner). An owner of None marks a viability
    or an existing support filter. Repeated argument positions have already
    been checked by the compiler. Output order fixes the order of support keys.
    """
    if not 1 <= len(output) <= 2:
        raise ValueError("Local support requires one or two output roles.")
    scopes = [tuple(variables) for variables, _, _ in inputs]
    if not set(output) <= set().union(*map(set, scopes)):
        raise ValueError("Unbound local output variable.")
    tree = rooted_join_tree(scopes, output)
    if tree is None:
        return None
    parents, order = tree
    root = len(inputs)
    scopes.append(tuple(output))
    children = [[] for _ in scopes]
    separators = {}
    for child in order[1:]:
        parent = parents[child]
        children[parent].append(child)
        separators[child] = tuple(v for v in scopes[child] if v in scopes[parent])

    messages = {}
    scanned = 0
    for node in reversed(order[1:]):
        variables, rows, _ = inputs[node]
        out_indices = [variables.index(v) for v in separators[node]]
        probes = [(child, [variables.index(v) for v in separators[child]])
                  for child in children[node]]
        message = {}
        for row in rows:
            scanned += 1
            key = tuple(row[i] for i in out_indices)
            if key in message:
                continue
            child_pointers = []
            for child, indices in probes:
                child_key = tuple(row[i] for i in indices)
                if child_key not in messages[child]:
                    break
                child_pointers.append((child, child_key))
            else:
                message[key] = (row, child_pointers)
        messages[node] = message

    root_children = children[root]
    stats = {"message_entries": sum(len(rows) for rows in messages.values()),
             "scanned_rows": scanned, "candidates": 0}
    if any(not messages[child] for child in root_children):
        return {}, stats
    full = [child for child in root_children if len(separators[child]) == len(output)]
    if full:
        seed = min(full, key=lambda child: len(messages[child]))
        positions = [separators[seed].index(v) for v in output]
        candidates = (tuple(key[i] for i in positions) for key in messages[seed])
    else:
        domains = []
        for variable in output:
            unary = [{key[0] for key in messages[child]}
                     for child in root_children if separators[child] == (variable,)]
            domains.append(set.intersection(*unary))
        candidates = product(*domains)

    probes = [(child, [output.index(v) for v in separators[child]]) for child in root_children]
    supports = {}
    for row in candidates:
        stats["candidates"] += 1
        pending = []
        for child, indices in probes:
            key = tuple(row[i] for i in indices)
            if key not in messages[child]:
                break
            pending.append((child, key))
        else:
            facts = []
            while pending:
                node, key = pending.pop()
                fact, pointers = messages[node][key]
                owner = inputs[node][2]
                if owner is not None:
                    facts.append((owner, fact))
                pending.extend(pointers)
            supports[row] = facts
    return supports, stats


def local_support(schema, tables, group, scope, children, policies, filters):
    inputs = [(*tables[name], name) for name in group]
    inputs.extend(((v,), {(value,) for value in policies[v]}, None) for v in sorted(children))
    inputs.extend((variables, rows, None) for variables, rows in filters)
    result = evaluate(inputs, scope)
    if result is None:
        return None
    preimages, _ = result
    positions = {name: [tables[name][0].index(v) for v in schema[name]] for name in group}
    return {key: [(name, tuple(row[i] for i in positions[name])) for name, row in facts]
            for key, facts in preimages.items()}
