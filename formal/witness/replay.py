"""Replay the two finite witness archives using just Python 3.10+.

No board generator or solver is imported. See PLAN.md for the verification
boundary. A dot or X leaves a cell free. Indices in both files start at zero.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import process_time
import gzip
import json

OUT = Path(__file__).resolve().parents[2] / 'outputs'
DIGEST = {
    'wide': '1ce6f612601ca34dc6b1f9cc189c8ef6f34056ea907cd5fc7684a10b197e3f79',
    'resolution': '03dd4e4ccdd69661bc76b63b067b23b867dfbfb959d2eb41554bee756a9ad5e7',
}
# Parameters of Widths.Inputs, in order n, j, h, l, c, s.
FAMILY = {
    'stairs15': (15, 2, 9, 2, 74, 18), 'three15': (15, 3, 9, 2, 82, 20),
    'three18': (18, 3, 9, 2, 98, 24), 'comb18r0': (18, 2, 3, 3, 36, 34),
    'comb18r1': (18, 2, 4, 3, 36, 34), 'comb18r2': (18, 2, 5, 3, 38, 34),
}
FIXED = {
    (15, 2): [3, 5, 7, 9, 13, 19, 21, 35, 41, 63], (15, 3): [3, 5, 7, 9],
    (18, 2): [3, 5, 7, 11, 17, 23], (18, 3): [3, 5, 7, 9, 15],
}


def require(ok, why):
    """Keep checks active under python -O."""
    if not ok:
        raise ValueError(why)


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), 'duplicate key')
    return dict(pairs)


def read(name):
    path = OUT / f'odd-formal-{name}-2026-12-28-r1.json.gz'
    require(sha256(path.read_bytes()).hexdigest() == DIGEST[name], 'archive hash')
    with gzip.open(path) as stream:
        data = stream.read(2**24 + 1)
    require(len(data) <= 2**24, 'archive limit')
    return json.loads(data, object_pairs_hook=unique)


def size(n, j, m):
    """Evaluate the four finite-case targets from Strip/Widths.lean."""
    if m in (3, 5):
        small = {(15, 2): (16, 34), (15, 3): (27, 43),
                 (18, 2): (36, 42), (18, 3): (36, 52)}
        return small[n, j][m == 5]
    if n == 15 and j == 2:
        return 9*m-7 + {7: 2, 13: 4, 19: 6, 21: 2, 35: 2, 41: 4, 63: 2}.get(m, 0)
    if n == 15:
        return 10*m-8 + 2*(m == 9)
    if j == 2:
        return 34*(m//3)+2+2*(m%3 == 2) + {11: 6, 17: 4, 23: 2}.get(m, 0)
    return 12*m-10 + {7: 1, 9: 6, 15: 2}.get(m, 0)


def pins(rows):
    return {p for p, c in enumerate(''.join(rows)) if c in '1234'}


def board(rows, n, j, m, total):
    require(len(rows) == m and all(len(row) == n for row in rows), 'dimensions')
    palette = set(''.join(rows)) - set('.X')
    require(palette <= set('1234') and len(palette) <= j, 'palette')
    require(len(pins(rows)) == total, 'pin count')


def clauses(rows, above, below):
    """Cell p has variables 4*p+1 through 4*p+4. Use preceding neighbours."""
    n = len(above)
    for p, c in enumerate(''.join(rows)):
        y, x = divmod(p, n)
        base = 4*p
        vs = tuple(base+k for k in range(1, 5))
        yield vs
        for u, v in combinations(vs, 2):
            yield (-u, -v)
        if c in '1234':
            yield (base+int(c),)
        if x in (0, n-1):
            yield (-base-2,)
        for edge, side in [(0, above), (len(rows)-1, below)]:
            if y == edge and side[x] != '.':
                yield (-base-int(side[x]),)
        for v in vs:
            if x:
                yield (4-v, -v)
            if y:
                yield (4*n-v, -v)


def trace(obj, rows, top, bottom, target=None, first=False):
    """Check a contradiction or all requested positive facts on one row."""
    row = (0 if first else len(rows)-1) if target else None
    expected = dict(rows=rows, above=top, below=bottom, target=target, row=row)
    require(obj['input'] == expected, 'boundary')
    cs, steps = obj['clauses'], obj['steps']
    require(all(type(v) is int for c in cs for v in c), 'literal')
    require(Counter(map(tuple, cs)) == Counter(clauses(rows, top, bottom)), 'clauses')
    units = []
    for i, (v, source, refs) in enumerate(steps):
        require(type(source) is int and 0 <= source < len(cs), 'source')
        reason = cs[source]
        require(type(v) is int and (v in reason or
                (v == 0 and target is None and i == len(steps)-1)), 'conclusion')
        require(all(type(r) is int and 0 <= r < i for r in refs), 'prior')
        require([units[r] for r in refs] == [-a for a in reason if a != v], 'resolution')
        units.append(v)
    wanted = {0} if target is None else {
        4*(row*len(top)+x)+int(c) for x, c in enumerate(target) if c != '.'}
    require(bool(wanted) and wanted <= set(units), 'target')


def cuts(name, proofs, header, spec):
    """Reconstruct the oriented word ADZ, prove its cut conditions, undo reversal."""
    n, j, h, length, c, s = spec
    head, body, end = (proofs[name+'/'+k] for k in ('A', 'D', 'DZ'))
    a, d, dz = (obj['input']['rows'] for obj in (head, body, end))
    z = dz[len(d):]
    f, g = head['input']['target'], end['input']['target']
    rev = name == 'three15'
    require(header == dict(forced=f, back=g, reverse=rev, offset=0, p=0), 'cut')
    require(f and (g is not None) == (name == 'three18'), 'cut direction')
    for mask in (f, g) if g is not None else (f,):
        require(len(mask) == n and set(mask) <= set('.1234') and mask != '.'*n, 'mask')
    require(a and z and len(d) == length and len(a+z) == h, 'block lengths')
    board(a+d+z, n, j, h+length, c+s)
    require(len(pins(d)) == s, 'block weight')
    frame, free = '2'*n, '.'*n
    trace(head, a, frame, free, f)
    trace(body, d, f, free, f)
    trace(end, d+z, f, frame, g, first=True)
    if g is not None:
        trace(proofs[name+'/returnD'], d, f, g, g, first=True)
        trace(proofs[name+'/returnA'], a, frame, g)
    return (z[::-1], d[::-1], a[::-1]) if rev else (a, d, z)


def completion(rows, pin, loops, sol):
    """All true edges, all retained pins and each additional seam."""
    m, n = len(rows), len(rows[0])
    require(len(sol) == m and all(len(line) == n for line in sol), 'shape')
    for y, line in enumerate(sol):
        for x, c in enumerate(line):
            require(c in '1234', 'colour')
            if x in (0, n-1) or y in (0, m-1):
                require(c != '2', 'frame')
            require((not x or c != line[x-1]) and (not y or c != sol[y-1][x]), 'edge')
            if rows[y][x] in '1234':
                require((c != rows[y][x]) == (pin == y*n+x), 'pin')
    for top, last in loops:
        require(0 <= top <= last < m and not top <= pin//n <= last, 'loop location')
        require(all(sol[top][x] != sol[last][x] for x in range(n)), 'seam')


def check_cases(rows, eligible, loops, fills, total):
    require(set(fills) == set(map(str, eligible)), 'coverage')
    for p in eligible:
        completion(rows, p, loops, fills[str(p)])
    total['fillings'] += len(eligible)
    total['seams'] += len(loops)*len(eligible)


def cases(a, d, z, threshold):
    """Release in A/Z or one marked D. Repeat only whole unmodified blocks."""
    h, l, n = len(a), len(d), len(d[0])

    def loop(i):
        return (h+i*l, h+(i+1)*l-1)

    # Outside: include k=1 and, for combs, k=2 with the last D repeatable.
    for k in range(1, threshold+1):
        rows = a+d*k+z
        outer = {p for p in pins(rows) if not h <= p//n < h+k*l}
        yield f'outside/{k}', rows, outer, [loop(k-1)] if k == threshold else []
    # Inside: the marked block has i predecessors and r successors.
    for i in (0, 1):
        for r in range(threshold+1):
            loops = [loop(0)] if i else []
            if r == threshold:
                loops.append(loop(i+r))
            inner = {(h+i*l)*n+p for p in pins(d)}
            yield f'middle/{i}/{r}', a+d*(i+1+r)+z, inner, loops


def controls(obj):
    """Make deliberate corruptions after unpacking the authentic objects."""
    rows = obj['input']['rows']
    frame = '2'*len(rows[0])
    steps = obj['steps'].copy()
    i = next(i for i, (_, _, refs) in enumerate(steps) if refs)
    steps[i] = [*steps[i][:2], [i]]
    bad_clause = dict(obj, clauses=obj['clauses'][1:])
    # A valid tiny board after release. Rows 1 and 3 coincide, so cannot loop.
    tiny, sol = ['1.', '..', '..', '..'], ['31', '13', '31', '13']
    completion(tiny, 0, [], sol)
    for error, call in [
        ('clauses', lambda: trace(bad_clause, rows, frame, frame)),
        ('prior', lambda: trace(dict(obj, steps=steps), rows, frame, frame)),
        ('boundary', lambda: trace(obj, rows, '.'*len(frame), frame)),
        ('coverage', lambda: check_cases(tiny, pins(tiny), [], {}, Counter())),
        ('frame', lambda: completion(tiny, 0, [], ['21']+sol[1:])),
        ('seam', lambda: completion(tiny, 0, [(1, 3)], sol)),
    ]:
        try:
            call()
        except ValueError as exc:
            require(str(exc) == error, 'unexpected rejection')
        else:
            raise ValueError('accepted corruption: '+error)


def main():
    start = process_time()
    proofs, answers = read('resolution'), read('wide')
    fixed = {f'{j}-{m}x{n}': (n, j, m) for (n, j), heights in FIXED.items() for m in heights}
    local = {name+'/'+part for name in FAMILY for part in ('A', 'D', 'DZ')}
    local.update({'three18/returnA', 'three18/returnD'})
    require(set(proofs) == set(fixed) | local, 'task list')
    require(set(answers) == set(fixed) | set(FAMILY), 'release list')
    total = Counter()
    for key, (n, j, m) in fixed.items():
        rows = proofs[key]['input']['rows']
        board(rows, n, j, m, size(n, j, m))
        trace(proofs[key], rows, '2'*n, '2'*n)
        check_cases(rows, pins(rows), [], answers[key], total)
    for key, spec in FAMILY.items():
        a, d, z = cuts(key, proofs, answers[key]['reject'], spec)
        fills = answers[key]['fills']
        reps = dict((k, args) for k, *args in cases(a, d, z, 2 if key.startswith('comb') else 1))
        require(fills.keys() == reps.keys(), 'case list')
        for label, args in reps.items():
            check_cases(*args, fills[label], total)
        total['template_cases'] += len(reps)
    require(total == dict(template_cases=39, fillings=4559, seams=1122), 'totals')
    controls(proofs['2-3x15'])
    require(process_time()-start < 120, 'time limit')
    print(json.dumps(dict(total, tasks=len(proofs), families=len(FAMILY), fixed=len(fixed),
                          steps=sum(len(obj['steps']) for obj in proofs.values()),
                          corruptions_rejected=6), sort_keys=True))


if __name__ == '__main__':
    main()
