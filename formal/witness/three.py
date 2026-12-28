"""Translate a small subset of the numerical evidence into explicit Lean terms.

The input numbers are only hints. The generated terms prove actual grid
statements and are typechecked independently of this Python program.
"""
from argparse import ArgumentParser
from pathlib import Path
from time import process_time
from replay import read, require

OUT = Path(__file__).resolve().parents[1] / 'Strip' / 'Examples.lean'
SPEC = [(15, 2, 16), (15, 3, 27), (18, 2, 36)]


def pack(row, base):
    """Store the first column in the least significant digit."""
    if base == 8:
        return sum((int(s) if s in '1234' else 0) * 8**x for x, s in enumerate(row))
    require(set(row) <= set('1234'), 'not a full row')
    return sum((int(s)-1) * 4**x for x, s in enumerate(row))


def dependencies(steps):
    """Prune unit deductions not used by the terminal contradiction."""
    require(0 < len(steps) <= 4000 and steps[-1][0] == 0, 'missing final step')
    active = {len(steps)-1}
    for i in reversed(range(len(steps))):
        if i in active:
            require(all(0 <= k < i for k in steps[i][2]), 'bad pointer')
            active.update(steps[i][2])
    return sorted(active)


def forbidden(n, y, x, height):
    """Recover a boundary inequality at the indicated cell."""
    if y == 0:
        return f'(init {x}) ▸ Ne.symm (e0.1 {x})'
    if y == height-1:
        return f'stop {x}'
    require(x in (0, n-1), 'not a boundary')
    return f'e{y}.2.2.1 {x} (by decide)'


def neighbour(y, x, r, t):
    """Orient the actual edge from the destination toward the known colour."""
    require(abs(r-y) + abs(t-x) == 1, 'non-edge')
    if r == y:
        edge = f'e{y}.2.1 {min(x,t)} {max(x,t)} rfl'
    else:
        edge = f'e{max(y,r)}.1 {x}'
    return f'({edge})' if (y,x) < (r,t) else f'(Ne.symm ({edge}))'


def proof(n, task):
    """Type each intermediate fact with its literal's cell and colour."""
    height = len(task['input']['rows'])
    steps = task['steps']
    if height == 3:
        require(len(steps) <= 3000, 'three-row step limit')
    for i in dependencies(steps):
        v, ci, refs = steps[i]
        clause = task['clauses'][ci]
        y,x = divmod((abs(v or clause[0])-1)//4, n)
        c = (abs(v)-1)%4
        cell = f'{"xyz"[y]} {x}' if height == 3 else f'r{y} {x}'
        args = ' '.join(f'h{k}' for k in refs)
        if v == 0:
            yield f'  exact empty ({cell}) {args}'
            continue
        if len(clause) == 1:
            term = f'e{y}.2.2.2 {x} {c} rfl' if v > 0 else forbidden(n,y,x,height)
        elif len(clause) == 2:
            r,t = divmod((steps[refs[0]][0]-1)//4, n)
            term = f'exclude {neighbour(y,x,r,t)} {args}'
        else:
            require(len(clause) == 4 and v > 0, 'unknown reason')
            term = f'only{c} ({cell}) {args}'
        sign = '=' if v > 0 else '≠'
        yield f'  have h{i} : {cell} {sign} {c} := {term}'


def generate():
    """Generate three minimal conflicts and one palette transfer."""
    jobs, answers = read('resolution'), read('wide')
    yield """import Strip.ThreeRows

/-!
# Explicit witnesses for height three

Reproduce using formal/witness/three.py. Unit labels retain their original
zero-based numbers. Every edge and boundary claim is a projection from
the actual three-row walk. The release tables are ordinary base-four rows.
-/
namespace Strip.Examples

open Grid ThreeRows

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
"""
    for n,j,p in SPEC:
        name = f'{j}-3x{n}'
        task, fills = jobs[name], answers[name]
        rows = task['input']['rows']
        palette = sorted({int(c)-1 for c in ''.join(rows) if c in '1234'})
        require(len(rows) == 3 and all(len(row)==n for row in rows), 'shape')
        require(len(fills)==p and len(palette)<=j, 'wrong budget or size')
        label = f'w{n}b{j}'
        yield f'namespace {label}'
        for r,row in enumerate(rows):
            yield f'-- {row}'
            yield f'def p{r} : Pins {n} := pins {pack(row,8)}'
            yield f'def f{r} (i : Fin {n}) : Picture :='
            data = []
            for x,s in enumerate(row):
                k = str(r*n+x)
                require((k in fills) == (s in "1234"), 'omitted release')
                record = tuple(pack(a,4) for a in fills[k]) if k in fills else (0,0,0)
                data.append(str(record))
            yield '  ([' + ',\n    '.join(data)+'] : List Picture).getD i.val (0,0,0)\n'
        yield f'theorem impossible : ¬ (rect {n} {j}).can [p0,p1,p2] := by'
        yield '  rintro ⟨w, ⟨u, init, x, e0, y, e1, z, e2, last⟩, stop⟩'
        yield '  change z = w at last\n  subst w'
        yield from proof(n, task)
        yield f'\ntheorem realized : attained {n} {j} 3 {p} := by'
        yield f'  apply witness p0 p1 p2 {palette} f0 f1 f2'
        yield '  · decide +kernel\n  · decide +kernel\n  · exact impossible'
        yield '  · decide +kernel\n  · decide +kernel\n  · decide +kernel'
        yield f'\nend {label}\n'
    yield """theorem both18 : attained 18 3 3 36 := by
  obtain ⟨w, rows, ok, weight⟩ := w18b2.realized
  exact ⟨w, rows, rect_minimal_mono 18 2 3 (by decide) w ok, weight⟩

theorem lower : 16 ≤ optimum 15 2 3 ∧ 27 ≤ optimum 15 3 3 ∧
    36 ≤ optimum 18 2 3 ∧ 36 ≤ optimum 18 3 3 :=
  ⟨(optimum_spec 15 2 3 (by decide) (by decide) (by decide)).2 _ w15b2.realized,
   (optimum_spec 15 3 3 (by decide) (by decide) (by decide)).2 _ w15b3.realized,
   (optimum_spec 18 2 3 (by decide) (by decide) (by decide)).2 _ w18b2.realized,
   (optimum_spec 18 3 3 (by decide) (by decide) (by decide)).2 _ both18⟩

end Strip.Examples"""


if __name__ == '__main__':
    start = process_time()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='create missing file')
    args = parser.parse_args()
    text = '\n'.join(generate()) + '\n'
    require(process_time()-start < 120, 'time limit')
    if args.write:
        with OUT.open('x', encoding='utf-8') as out:
            out.write(text)
    else:
        require(OUT.read_text(encoding='utf-8') == text, 'Lean term file differs')
    print('Three-row translations match the archived inputs.')
