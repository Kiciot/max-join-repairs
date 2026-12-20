"""A reference compiler for fixed, self-join-free, variable-only unary-key queries.
Schema = {relation: (key_variable, other_variable, ...)}. Rows are tuples.
"""
from collections import Counter, defaultdict
from math import prod
from pathflow import solve_path, verifies_separator


def connected(vertices,arcs):
    neighbors={v:set() for v in vertices}
    for u,v in arcs: neighbors[u].add(v);neighbors[v].add(u)
    remaining=set(vertices)
    while remaining:
        queue=[min(remaining)];seen=set(queue)
        for v in queue:
            for u in sorted(neighbors[v]-seen):seen.add(u);queue.append(u)
        remaining-=seen
        yield seen


def reachable(start,out):
    seen={start};queue=[start]
    for v in queue:
        for u in out[v]-seen:seen.add(u);queue.append(u)
    return seen


def plan(schema):
    vertices=set(v for scope in schema.values() for v in scope)
    arcs={(scope[0],v) for scope in schema.values() for v in scope if v!=scope[0]}
    adj={v:{y for x,y in arcs if x==v} for v in vertices}
    rev={v:{x for x,y in arcs if y==v} for v in vertices}
    scc={v:tuple(sorted(reachable(v,adj)&reachable(v,rev))) for v in vertices}
    plans=[]
    for component in connected(vertices,arcs):
        sccs={scc[v] for v in component}
        incoming={group:set() for group in sccs}
        for x,y in arcs:
            if x in component and scc[x]!=scc[y]: incoming[scc[y]].add(scc[x])
        sources=[group for group in sccs if not incoming[group]]
        if len(sources)!=1 or any(len(p)>1 for p in incoming.values()):
            raise ValueError("multiple sources or a merge")
        source=sources[0]
        if any(len(g)>1 for g in sccs if g!=source):raise ValueError("nonsingleton descendant SCC")
        rootset=set(source)
        neighbors={v:(adj[v]|rev[v]) & rootset for v in source}
        end=[v for v in source if len(neighbors[v])<=1]
        if not end or any(len(s)>2 for s in neighbors.values()):
            raise ValueError("root is not an undirected path")
        root=[min(end)]
        while True:
            nxt=neighbors[root[-1]]-set(root)
            if not nxt:break
            root.append(next(iter(nxt)))
        group_atoms={rel for rel,scope in schema.items() if scope[0] in rootset}
        grouped=[]
        childvars={r:set(schema[r])-rootset for r in group_atoms}
        while group_atoms:
            first=min(group_atoms); group_atoms.remove(first); group=[first]
            for rel in group:
                new={r for r in group_atoms if childvars[rel]&childvars[r]}
                group_atoms-=new; group+=sorted(new)
            variables=set(v for r in group for v in schema[r])
            scope=tuple(v for v in root if v in variables)
            if len(scope)>2 or (len(scope)==2 and root.index(scope[1])!=root.index(scope[0])+1):
                raise ValueError("nonlocal root group")
            grouped.append((scope,tuple(group)))
        # Root-only filters make useful semijoin seeds for later child joins.
        grouped.sort(key=lambda item:(any(childvars[r] for r in item[1]),item))
        plans.append((component,root,grouped,{u:adj[u] for u in component-rootset}))
    return plans


def relation(schema,rows):
    variables=tuple(dict.fromkeys(schema))
    data=set()
    for row in rows:
        if len(row)!=len(schema):raise ValueError("wrong fact arity")
        assignment=dict(zip(schema,row))
        if all(assignment[v]==a for v,a in zip(schema,row)):
            data.add(tuple(assignment[v] for v in variables))
    return variables,data


def join(tables):
    """Index each relation by the variables already bound at that step."""
    if any(not rows for vs,rows in tables): return
    pending=list(tables);bound=[];steps=[]
    while pending:
        best=min(range(len(pending)),key=lambda j:(-len(set(pending[j][0]) & set(bound)),
                                                    len(pending[j][1]),pending[j][0]))
        variables,rows=pending.pop(best)
        shared=[v for v in variables if v in bound]
        fresh=[v for v in variables if v not in bound]
        key_positions=[variables.index(v) for v in shared]
        new_positions=[variables.index(v) for v in fresh]
        index=defaultdict(list)
        for row in sorted(rows):
            index[tuple(row[i] for i in key_positions)].append(tuple(row[i] for i in new_positions))
        steps.append(([bound.index(v) for v in shared],index))
        bound+=fresh
    def visit(j,values):
        if j==len(steps):
            yield dict(zip(bound,values))
            return
        positions,index=steps[j]
        for additional in index.get(tuple(values[i] for i in positions),()):
            yield from visit(j+1,values+additional)
    yield from visit(0,())


def _save_preimages(schema, group, scope, bindings, representatives):
    found = {}
    for row in bindings:
        key = tuple(row[v] for v in scope)
        if key in found:
            continue
        if representatives:
            row = row.copy()
        for variables, kept, facts in representatives:
            pattern = tuple(row[v] for v in kept)
            row.update(zip(variables, facts[pattern]))
        found[key] = [(r, tuple(row[v] for v in schema[r])) for r in group]
    return found


def _local_group(schema, tables, group, scope, children, policies, filters, factored):
    # Count atoms, not positions. relation() has enforced repeated-column equality.
    private = set()
    if factored and children:
        uses = Counter(v for r in group for v in tables[r][0])
        private = {v for v in children if uses[v] == 1 and v not in scope}

    inputs = []
    representatives = []
    for r in group:
        variables, rows = tables[r]
        hidden = [(i, policies[v]) for i, v in enumerate(variables) if v in private]
        if not hidden:
            inputs.append((variables, rows))
            continue
        kept = tuple(v for v in variables if v not in private)
        positions = [variables.index(v) for v in kept]
        facts = {}
        for row in rows:
            if all(row[i] in viable for i, viable in hidden):
                pattern = tuple(row[i] for i in positions)
                if pattern not in facts or row < facts[pattern]:
                    facts[pattern] = row
        # A dict also serves as a relation of its pattern keys for join().
        inputs.append((kept, facts))
        representatives.append((variables, kept, facts))
    inputs.extend(((v,), {(a,) for a in policies[v]}) for v in children if v not in private)
    inputs.extend(filters)
    return _save_preimages(schema, group, scope, join(inputs), representatives)


def support(schema,instance,component_plan, *, factored=True, join_strategy="indexed"):
    if join_strategy not in ("indexed", "tree"):
        raise ValueError("Local join strategy must be indexed or tree.")

    def build_local(schema, tables, group, scope, children, policies, filters, factored):
        if join_strategy == "tree":
            from join_tree_support import local_support
            result = local_support(schema, tables, group, scope, children, policies, filters)
            if result is not None:
                return result
        return _local_group(schema, tables, group, scope, children, policies, filters, factored)

    component,root,grouped,children=component_plan
    tables={r:relation(vs,instance[r]) for r,vs in schema.items() if vs[0] in component}
    domains={v:set() for v in component}
    for vs,rows in tables.values():
        for j,v in enumerate(vs):domains[v].update(row[j] for row in rows)
    policies={}
    def visit(u):
        if u in policies:return
        for v in sorted(children[u]):visit(v)
        atoms=[r for r in tables if schema[r][0]==u]
        if not atoms:
            policies[u]={v:[] for v in domains[u]};return
        local = build_local(schema, tables, atoms, (u,), children[u], policies, (), factored)
        policies[u] = {a: facts for (a,), facts in local.items()}
    for u in children:visit(u)
    unary={v:set(domains[v]) for v in root}
    binary={}
    local=[]
    for scope,group in grouped:
        childset=set(v for r in group for v in schema[r] if v not in root)
        filters = [(scope, binary[scope])] if len(scope)==2 and scope in binary else []
        filters.extend(((v,), {(a,) for a in unary[v]}) for v in scope)
        preimages = build_local(schema, tables, group, scope, childset, policies, filters, factored)
        if len(scope)==1:unary[scope[0]]&={t[0] for t in preimages}
        else:binary[scope]=set(preimages)
        local.append((scope,preimages))
    edges=[{(x,y) for x,y in binary[u,v] if x in unary[u] and y in unary[v]}
           for u,v in zip(root,root[1:])]
    return edges,unary[root[0]],policies,local


def compile_repair(schema,instance, *, factored=True, join_strategy="indexed"):
    repair={r:{} for r in schema}
    for r in schema:
        for row in sorted(instance[r]):repair[r].setdefault(row[0],row)
    cuts=[];sizes=[]
    for part in plan(schema):
        edges,first,policies,local=support(schema,instance,part, factored=factored, join_strategy=join_strategy)
        paths,cut=solve_path(edges,first)
        for policy in policies.values():
            for choices in policy.values():
                for rel,row in choices:repair[rel][row[0]]=row
        for path in paths:
            values=dict(zip(part[1],path))
            for scope,preimages in local:
                for rel,row in preimages[tuple(values[v] for v in scope)]:
                    repair[rel][row[0]]=row
        cuts.append(cut);sizes.append(len(paths))
    return prod(sizes),repair,cuts


def check(schema,instance,repair,cuts,claimed, *, factored=True, join_strategy="indexed"):
    if set(repair)!=set(schema):return False
    for rel,rows in instance.items():
        if set(repair[rel])!={r[0] for r in rows}:return False
        if any(row not in rows or key!=row[0] for key,row in repair[rel].items()):return False
    parts=plan(schema)
    if len(parts)!=len(cuts):return False
    upper_values=[];lower_values=[]
    for item,cut in zip(parts,cuts):
        edges,first,_,_=support(schema,instance,item, factored=factored, join_strategy=join_strategy)
        if not verifies_separator(edges,cut,first):return False
        upper_values.append(len(set(map(tuple,cut))))
        rels=[r for r,variables in schema.items() if variables[0] in item[0]]
        lower_values.append(sum(1 for _ in join([relation(schema[r],repair[r].values()) for r in rels])))
    return prod(upper_values)==claimed==prod(lower_values)

