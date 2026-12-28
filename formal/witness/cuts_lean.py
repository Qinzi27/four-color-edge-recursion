"""Convert the 20 local proofs of nonextension into six concrete Lean cuts.

All board coordinates in the resulting theorems use their original order.
For the reversed archive of three15 only the decoding of original row
indices changes. At a return cut, an incoming row *avoids* the named
colours on the first row below. No external logical premise is imported.
Run with --write to create a missing file, or with no options to verify.
"""
from argparse import ArgumentParser
from pathlib import Path
from time import process_time

from replay import FAMILY, cuts, read, require
from three import neighbour

OUT = Path(__file__).resolve().parents[1] / 'Strip' / 'Cuts.lean'


def marked(mask):
    """Convert a partial row of colours into ordered zero-based point facts."""
    return [(x, int(c) - 1) for x, c in enumerate(mask) if c != '.']


def predicate(name, mask, avoid):
    """Write a conjunction of facts, ignoring unknown positions."""
    rel = '≠' if avoid else '='
    parts = [f'w {x} {rel} {c}' for x, c in marked(mask)]
    require(len(parts) >= 2, 'unexpected mask')
    return f'def {name} (w : Full {len(mask)}) : Prop :=\n  ' + ' ∧\n  '.join(parts)


def field(term, mask, x, c):
    """Project the required conjunct, using an unpaired final field."""
    data = marked(mask)
    i = data.index((x, c))
    return term + '.2' * i + ('.1' if i + 1 < len(data) else '')


def hypotheses(part, rev, height, head):
    """Open the actual path. A reversed terminal task uses the path A then D."""
    def walk(lo, hi, reach=False, end='last'):
        prefix = 'src, init, ' if reach else ''
        seq = ', '.join(f'r{y}, e{y}' for y in range(lo, hi))
        return f'⟨{prefix}{seq}, {end}⟩'

    if rev and part == 'DZ':
        require(0 < head < height, 'split point')
        yield f'rintro middle dst {walk(0,head,True,"splitEq")} {walk(head,height)} far'
        yield f'change r{head-1} = middle at splitEq'
        yield 'subst middle'
    elif rev:
        yield f'rintro src dst {walk(0,height)} ' + ('stop' if part == 'A' else 'far')
    elif part in ('A', 'returnA'):
        yield f'rintro dst {walk(0,height,True)}' + (' far' if part == 'returnA' else '')
    else:
        extra = {'D': '', 'DZ': ' stop', 'returnD': ' far'}[part]
        yield f'rintro src dst known {walk(0,height)}' + extra
    yield f'change r{height-1} = dst at last'
    yield 'subst dst'


def boundary(part, rev, n, height, y, x, c, upper, lower):
    """Every negative unit comes from an actual frame or a cut hypothesis."""
    if x in (0, n-1) and c == 1:
        return f'e{y}.2.2.1 {x} (by decide)'
    if y == 0 and upper[x] == str(c+1):
        if rev or part in ('A', 'returnA'):
            require(c == 1 and (not rev or part == 'DZ'), 'top edge')
            term = f'(init {x})'
        else:
            term = field('known', upper, x, c)
        return f'exclude (Ne.symm (e0.1 {x})) {term}'
    require(y == height-1 and lower[x] == str(c+1), 'bottom edge')
    if (rev and part == 'A') or (not rev and part == 'DZ'):
        require(c == 1, 'frame colour')
        return f'stop {x}'
    return field('far', lower, x, c)


def derive(obj, part, rev, rows, head):
    """Follow the transitive dependencies of every requested literal."""
    data, steps = obj['input'], obj['steps']
    height, n = len(rows), len(rows[0])
    require(0 < len(steps) <= 600, 'step limit')
    require(rows == (data['rows'][::-1] if rev else data['rows']), 'row orientation')
    upper, lower = data['above'], data['below']
    if rev:
        upper, lower = lower, upper

    def point(v):
        yy, xx = divmod((abs(v)-1)//4, n)
        require(0 <= yy < height, 'invalid position')
        return (height-1-yy if rev else yy), xx

    target = data['target']
    if target:
        table = {v: i for i, (v, _, _) in enumerate(steps)}
        goals = [table[4*(n*data['row']+x)+c+1] for x,c in marked(target)]
    else:
        require(steps[-1][0] == 0, 'terminal contradiction')
        goals = [len(steps)-1]
    active = set(goals)
    for i in reversed(range(len(steps))):
        if i in active:
            require(all(0 <= k < i for k in steps[i][2]), 'forward reference')
            active.update(steps[i][2])

    yield from hypotheses(part, rev, height, head)
    for i in sorted(active):
        v, source, refs = steps[i]
        clause = obj['clauses'][source]
        y, x = point(v or clause[0])
        c = (abs(v)-1)%4
        cell = f'r{y} {x}'
        args = ' '.join(f'h{k}' for k in refs)
        if not v:
            require(len(refs) == 4, 'final exclusion')
            yield f'exact empty ({cell}) {args}'
            continue
        if len(clause) == 1:
            if v > 0:
                require(rows[y][x] == str(c+1), 'missing pin')
                term = f'e{y}.2.2.2 {x} {c} rfl'
            else:
                term = boundary(part, rev, n, height, y, x, c, upper, lower)
        elif len(clause) == 2:
            require(v < 0 and len(refs) == 1, 'binary rule')
            other = steps[refs[0]][0]
            require(other > 0 and (other-1)%4 == c, 'colour mismatch')
            r, t = point(other)
            term = f'exclude {neighbour(y,x,r,t)} {args}'
        else:
            require(v > 0 and len(clause) == 4 and len(refs) == 3, 'colour rule')
            term = f'only{c} ({cell}) {args}'
        op = '=' if v > 0 else '≠'
        yield f'have h{i} : {cell} {op} {c} := {term}'

    if target:
        # A forward invariant records the colour on the ending row.
        # A backward one transfers the first-row colour to the preceding row.
        back = rev or part in ('DZ', 'returnD')
        terms = []
        for i in goals:
            y, x = point(steps[i][0])
            require(y == (0 if back else height-1), 'cut row')
            terms.append(f'exclude (e0.1 {x}) h{i}' if back else f'h{i}')
        yield 'exact ⟨' + ',\n  '.join(terms) + '⟩'


def generate():
    """Use the original six templates and the corresponding abstract cut rules."""
    proofs, archive = read('resolution'), read('wide')
    yield """import Strip.Blocks
import Strip.Return

/-!
# Verified nonextension cuts for six families of boards

Regenerate with formal/witness/cuts_lean.py. The subscripts of h refer
to the original archived deduction numbers. Actual row numbers start at 0
in each local task. Each return mask gives inequalities on the row above.
-/
namespace Strip.Cuts

open Grid ThreeRows

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
"""
    count = 0
    for name, spec in FAMILY.items():
        n, j = spec[:2]
        header = archive[name]['reject']
        a, d, z = cuts(name, proofs, header, spec)
        rev = header['reverse']
        f, g = header['forced'], header['back']
        yield 'namespace '+name+'\n'
        yield predicate('mask', f, rev)+'\n'
        if g:
            yield predicate('retMask', g, True)+'\n'
        base = 'Blocks.' + name
        yield f'theorem cut : Strip.Return.Cut (Grid.rect {n} {j})'
        yield f'    {base}.a {base}.d {base}.z := by'
        if rev:
            yield '  refine Strip.Return.Cut.backward mask ?_ ?_ ?_'
            tasks = {'A': z, 'D': d, 'DZ': a+d}
        else:
            tasks = {'A': a, 'D': d, 'DZ': d+z}
            if g:
                yield '  refine ⟨mask, retMask, ?_, ?_, ?_, ?_, ?_⟩'
                tasks.update(returnD=d, returnA=a)
            else:
                yield '  refine Strip.Return.Cut.forward mask ?_ ?_ ?_'
        for part, rows in tasks.items():
            key = name+'/'+part
            yield '  -- '+key
            for i, line in enumerate(derive(proofs[key], part, rev, rows, len(a))):
                yield ('  · ' if not i else '    ') + line.replace('\n', '\n    ')
            count += 1
        yield '\nend '+name+'\n'
    require(count == 20, 'wrong number of tasks')
    yield 'end Strip.Cuts'


if __name__ == '__main__':
    start = process_time()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='create if absent')
    args = parser.parse_args()
    payload = ('\n'.join(generate())+'\n').encode('utf-8')
    require(process_time()-start < 120, 'translation time limit')
    if args.write and not OUT.exists():
        with OUT.open('xb') as out:
            out.write(payload)
    else:
        require(OUT.read_bytes() == payload, 'cut proof mismatch')
    print('Six concrete cuts match all 20 local trace tasks.')
