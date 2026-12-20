#!/usr/bin/env python3
"""Small independent SQLite control for filtering absent local witnesses.

These controls are separate from the timed stress experiment. They address a
specific risk: the stress family makes every local branch feasible, so a routine
that accidentally skipped an existence check could pass only that family.
"""
import json
import random
import sqlite3
from pathlib import Path

from support_stress import make_instance, separator_reuse, streaming_join, validate_preimages


QUERY = """
SELECT E.x AS x, E.y AS y, E.u AS u, F.v AS v, G.w AS w
FROM E JOIN F ON E.y=F.y AND E.u=F.u
JOIN G ON F.y=G.y AND F.v=G.v
JOIN H ON G.y=H.y AND G.w=H.w
"""


def sql_answer(data):
    connection = sqlite3.connect(':memory:')
    for name, columns in (('E', 'x,y,u'), ('F', 'y,u,v'), ('G', 'y,v,w'), ('H', 'y,w')):
        connection.execute(f'CREATE TABLE {name} ({columns})')
        marks = ','.join('?' for _ in columns.split(','))
        connection.executemany(f'INSERT INTO {name} VALUES ({marks})', data[name])
    support = set(connection.execute(f'SELECT DISTINCT x,y FROM ({QUERY})'))
    bindings = connection.execute(f'SELECT COUNT(*) FROM ({QUERY})').fetchone()[0]
    connection.close()
    return support, bindings


def main():
    original, _, _ = make_instance(n=16, k=2, seed=20261129)
    plans = [('unpruned', {}), ('prune_H', {'H': .35}),
             ('prune_F', {'F': .45}), ('prune_G', {'G': .45}),
             ('prune_all', {'E': .2, 'F': .35, 'G': .35, 'H': .35})]
    rows = []
    for index, (name, drop_rates) in enumerate(plans):
        rng = random.Random(982451653 + index)
        data = {relation: [fact for fact in facts
                           if rng.random() >= drop_rates.get(relation, 0)]
                for relation, facts in original.items()}
        expected, bindings = sql_answer(data)
        naive, counted = streaming_join(data)
        optimized, _ = separator_reuse(data)
        assert counted == bindings
        validate_preimages(data, naive, expected)
        validate_preimages(data, optimized, expected)
        rows.append({'control': name, 'drop_probabilities': drop_rates,
                     'sqlite_supports': len(expected), 'sqlite_bindings': bindings,
                     'both_support_sets_match_sqlite': True,
                     'all_saved_preimages_valid': True,
                     'streaming_binding_count_matches_sqlite': True})
    report = {'sqlite_version': sqlite3.sqlite_version, 'query': QUERY.strip(),
              'purpose': 'Independent local-join semantic checks; no performance measurements',
              'controls': rows}
    target = Path(__file__).parent / 'validation_controls.json'
    target.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
