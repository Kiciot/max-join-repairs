"""Time support construction, flow and independent verification on the Section C.1 inputs."""
import argparse
import gzip
import json
import platform
import sys
from itertools import product
from pathlib import Path
from statistics import median
from time import process_time
from unittest.mock import patch

DATA = Path(__file__).resolve().parents[2] / 'replay' / 'artifact'
sys.path.insert(0, str(Path(__file__).resolve().parent))
import compiler


def milliseconds(start):
    return 1000 * (process_time() - start)


def timed_compile(schema, tables, strategy):
    make_support = compiler.support
    find_paths = compiler.solve_path
    times = {'support_ms': 0.0, 'flow_ms': 0.0, 'retained_support': 0}

    def support(*args, **kwargs):
        start = process_time()
        value = make_support(*args, **kwargs)
        times['support_ms'] += milliseconds(start)
        times['retained_support'] += sum(len(witnesses) for _, witnesses in value[3])
        return value

    def flow(*args, **kwargs):
        start = process_time()
        value = find_paths(*args, **kwargs)
        times['flow_ms'] += milliseconds(start)
        return value

    with patch.object(compiler, 'support', support), patch.object(compiler, 'solve_path', flow):
        start = process_time()
        result = compiler.compile_repair(schema, tables, join_strategy=strategy)
        times['producer_ms'] = milliseconds(start)
    return result, times


def measure(name, schema, tables, info):
    result = dict(case=name, facts=sum(map(len, tables.values())), **info)
    for strategy in ('indexed','tree'):
        counterplan = 'indexed' if strategy == 'tree' else 'tree'
        samples = []
        for _ in range(3):
            (answer, repair, cut), times = timed_compile(schema, tables, strategy)
            start = process_time()
            assert compiler.check(schema, tables, repair, cut, answer, join_strategy=strategy)
            times['check_ms'] = milliseconds(start)
            times['total_ms'] = times['producer_ms'] + times['check_ms']
            start = process_time()
            assert compiler.check(schema, tables, repair, cut, answer, join_strategy=counterplan)
            times['cross_check_ms'] = milliseconds(start)
            times['answer'] = answer
            samples.append(times)
        for count in ('retained_support','answer'):
            assert len({s[count] for s in samples}) == 1
        result[strategy] = {k:round(median(s[k] for s in samples),3) for k in samples[0]}
    for count in ('retained_support','answer'):
        assert result['indexed'][count] == result['tree'][count]
    return result


def instances():
    shapes = {
        'chain': {'R0':'xa', 'R1':'xab', 'R2':'xbc', 'R3':'xcd', 'R4':'xd'},
        'triangle': {'R':'xab', 'S':'xbc', 'T':'xca'}
    }
    for shape, schema in shapes.items():
        for n in (4,8,12):
            data = {r:{(0,*tail) for tail in product(range(n), repeat=len(scope)-1)}
                    for r,scope in schema.items()}
            yield f'{shape}-{n}', schema, data, {'bindings':n**(4 if shape=='chain' else 3)}

    with gzip.open(DATA/'year-input.json.gz','rt') as source:
        original = {name:set(map(tuple,rows)) for name,rows in json.load(source).items()}
    acm_ids = sorted({x for x,y in original['a']})
    schema = dict(a='xy', b='yx', c='yz', d='zy', p='xu', q='yu', s='yv', t='zv')
    for limit in (256,1024,len(acm_ids)):
        keep = set(acm_ids[:limit])
        tables = dict(original)
        for name in ('a','p'):
            tables[name] = {r for r in original[name] if r[0] in keep}
        tables.update(b={(y,x) for x,y in tables['a']},d={(z,y) for y,z in tables['c']})
        yield f'Leipzig-{limit}', schema, tables, {'acm_ids':limit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = [measure(*case) for case in instances()]
    assert [r['tree']['answer'] for r in rows] == [1]*6+[213,831,1884]
    report = {'system':platform.system(),'arch':platform.machine(),'python':platform.python_version(),
              'metric':'Three process-CPU medians in milliseconds from decoded records', 'rows':rows}
    out = json.dumps(report,indent=2)
    if args.output:
        args.output.write_text(out+'\n')
    else:
        print(out)


if __name__ == '__main__':
    main()
