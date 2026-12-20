"""Check local support projections and the two compile plans on original records."""
import gzip
import json
import sys
from itertools import product
from pathlib import Path
from random import Random

ARTIFACT = Path(__file__).resolve().parents[2] / 'replay' / 'artifact'
sys.path.insert(0, str(Path(__file__).resolve().parent))
import compiler
from join_tree_support import evaluate


def verify(inputs, scope):
    result = evaluate(inputs, scope)
    assert result is not None
    supports, stats = result
    joined = list(compiler.join([(variables, rows) for variables,rows,_ in inputs]))
    assert set(supports) == {tuple(row[v] for v in scope) for row in joined}
    owned = {owner:(variables, rows) for variables, rows, owner in inputs if owner is not None}
    for key, facts in supports.items():
        assert {name for name,_ in facts} == set(owned)
        assert len(facts) == len(owned)
        assignment = dict(zip(scope,key))
        for name, row in facts:
            variables, original = owned[name]
            assert row in original
            for variable, value in zip(variables,row):
                assert assignment.setdefault(variable,value) == value
        assert any(all(full[v] == a for v,a in assignment.items()) for full in joined)
    return len(joined), len(supports), stats


def compare(schema, data, expected=None):
    original = compiler.compile_repair(schema,data)
    planned = compiler.compile_repair(schema,data,join_strategy='tree')
    assert original[0] == planned[0]
    if expected is not None:
        assert planned[0] == expected
    # The unchanged indexed checker independently verifies the tree's repair and cut.
    assert compiler.check(schema,data,planned[1],planned[2],planned[0])
    assert compiler.check(schema,data,original[1],original[2],original[0],join_strategy='tree')


def main():
    n = 8
    schema = {'R0':('x','c0'),'R1':('x','c0','c1'),'R2':('x','c1','c2'),
              'R3':('x','c2','c3'),'R4':('x','c3')}
    data = {name:{(0,*row) for row in product(range(n),repeat=len(variables)-1)}
            for name, variables in schema.items()}
    inputs = [(variables,data[name],name) for name, variables in schema.items()]
    bindings, outputs, stats = verify(inputs,('x',))
    assert (bindings,outputs,stats['scanned_rows']) == (4096,1,208)
    compare(schema,data,1)
    print('five-atom shared chain', bindings, outputs, stats)

    cycle = [('xab',{(0,0,0),(0,1,1)},'R'),('xbc',{(0,0,0),(0,1,1)},'S'),
             ('xca',{(0,0,1),(0,1,0)},'T')]
    assert evaluate(cycle,('x',)) is None
    compare({r:s for s,_,r in cycle},{r:rows for s,rows,r in cycle},0)
    verify([(('x',),{(0,),(1,)},'P'),(('y',),{(0,),(1,),(2,)},'Q'),
            (('u',),{(3,)},'H')],('x','y'))
    verify([(('x','u'),{(0,0)},'R'),(('u',),{(1,)},None)],('x',))
    compare({'R':('x','x','u')},{'R':{(0,0,1),(0,1,2),(1,1,3)}},2)

    rng = Random(202711)
    shapes = [('xuv','uv','v'),('xyu','yu','uf'),('x','y','x','y')]
    cases = 0
    for shape in shapes:
        head = tuple(v for v in ('x','y') if any(v in scope for scope in shape))
        for _ in range(128):
            inputs = [(tuple(scope),{t for t in product(range(2),repeat=len(scope)) if rng.randrange(2)},rank)
                      for rank,scope in enumerate(shape)]
            verify(inputs,head)
            cases += 1
    print(cases,'random local input families matched direct join enumeration')

    with gzip.open(ARTIFACT / 'year-input.json.gz','rt') as source:
        tables={r:set(map(tuple,rows)) for r,rows in json.load(source).items()}
    tables.update(b={(y,x) for x,y in tables['a']},d={(z,y) for y,z in tables['c']})
    compare(dict(a='xy', b='yx', c='yz', d='zy', p='xu', q='yu', s='yv', t='zv'),tables,1884)
    print('bibliographic year records: both repairs and cuts verified at 1884')


if __name__ == '__main__':
    main()
