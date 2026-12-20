"""Generate the finite refutation for a 284-listing table with no five-row packing."""
import argparse
import gzip
import json
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
POPULATION = 284
PAIR_COLUMNS = ((0, 1), (0, 2), (1, 2))


def members(mask):
    while mask:
        first = mask & -mask
        mask -= first
        yield first.bit_length() - 1


def bitset(indices):
    return sum(1 << index for index in indices)


class Refutation:
    def __init__(self, supports):
        pairs = [set(map(tuple, table)) for table in supports]
        domains = (sorted({x for x, y in pairs[0]}), sorted({y for x, y in pairs[0]}),
                   sorted({z for x, z in pairs[1]}))
        cells = [row for row in product(*domains)
                 if all((row[a], row[b]) in table for (a, b), table in zip(PAIR_COLUMNS, pairs))]
        self.fibers = [bitset(i for i, row in enumerate(cells) if (row[a], row[b]) == key)
                       for (a, b), table in zip(PAIR_COLUMNS, pairs) for key in sorted(table)]
        self.disjoint = [bitset(i for i, other in enumerate(cells)
                                if all(a != b for a, b in zip(row, other))) for row in cells]
        self.full = (1 << len(cells)) - 1
        self.nodes = 0

    def add_mandatory(self, mandatory, allowed, new, steps):
        # Each newly forced four-row packing excludes all its possible fifth rows.
        common = self.disjoint[new]
        first = mandatory & common
        while first:
            bit = first & -first
            first -= bit
            j = bit.bit_length() - 1
            pair = common & self.disjoint[j]
            second = first & self.disjoint[j]
            while second:
                bit = second & -second
                second -= bit
                k = bit.bit_length() - 1
                triple = pair & self.disjoint[k]
                for last in members(second & self.disjoint[k]):
                    newly_excluded = allowed & triple & self.disjoint[last]
                    if newly_excluded:
                        allowed &= ~newly_excluded
                        if steps is not None:
                            steps.append(['quad', new, j, k, last])
        return allowed

    def packing(self, available, size):
        if size == 0:
            return 0
        while available.bit_count() >= size:
            first = available & -available
            available -= first
            index = first.bit_length() - 1
            rest = self.packing(available & self.disjoint[index], size-1)
            if rest is not None:
                return first | rest
        return None

    def close(self, mandatory, allowed, additions):
        self.nodes += 1
        steps = []
        def conclude(*end):
            return {'steps': steps, 'end': list(end)}
        while True:
            for index in members(additions & ~mandatory):
                allowed = self.add_mandatory(mandatory, allowed, index, steps)
                mandatory |= 1 << index
                if mandatory & ~allowed:
                    return conclude('forced')
                if allowed.bit_count() < POPULATION:
                    return conclude('capacity')
            additions = 0
            undecided = []
            for number, fiber in enumerate(self.fibers):
                if mandatory & fiber:
                    continue
                active = fiber & allowed
                if not active:
                    return conclude('empty', number)
                if active.bit_count() == 1:
                    if not (active & additions):
                        steps.append(['unit', number, active.bit_length()-1])
                    additions |= active
                else:
                    undecided.append((active.bit_count(), number, active))
            if not additions:
                break

        slack = allowed.bit_count() - POPULATION
        if slack < 45:
            available = allowed
            packs = []
            for _ in range(slack + 1):
                pack = self.packing(available, 5)
                if pack is None:
                    break
                packs.append(list(members(pack)))
                available &= ~pack
            else:
                return conclude('disjoint', packs)

        if undecided:
            size = min(entry[0] for entry in undecided)
            def priority(entry):
                residuals = [self.add_mandatory(mandatory, allowed, index, None).bit_count()
                             for index in members(entry[2])]
                return max(residuals), sum(residuals), entry[1]
            _, number, active = min((v for v in undecided if v[0] == size), key=priority)
            children = {str(i): self.close(mandatory, allowed, 1 << i) for i in members(active)}
            return conclude('fiber', number, children)

        pack = self.packing(allowed, 5)
        if pack is None:
            raise ValueError('The remaining allowed table contains no five-row packing.')
        children = {str(i): self.close(mandatory, allowed & ~(1 << i), 0)
                    for i in members(pack & ~mandatory)}
        return conclude('omit', list(members(pack)), children)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    with gzip.open(HERE/'gateway-support.json.gz', 'rt') as source:
        support_certificate = json.load(source)
    problem = Refutation(support_certificate['supports'])
    roots = {}
    for key, node in sorted(support_certificate['proof_nodes'].items()):
        if node.get('leaf') == 'done':
            root_packing = bitset(int(index) for index in key.split(','))
            roots[key] = problem.close(0, problem.full, root_packing)
    payload = json.dumps({'population': POPULATION, 'roots': roots},
                         separators=(',', ':'), sort_keys=True).encode()
    args.out.write_bytes(gzip.compress(payload, mtime=0))
    print(f'{len(roots)} starting packings, {problem.nodes} checked branches, {args.out.stat().st_size} bytes')


if __name__ == '__main__':
    main()
