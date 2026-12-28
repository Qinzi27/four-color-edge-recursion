"""Emit finite Lean witnesses from the two archives, without using a solver.

Each file contains the exact pin rows, proofs from actual neighbours,
and one completion per occupied position. The generated theorem names
and input lists are also checked in Strip.lean via the axiom audit.
"""
from argparse import ArgumentParser
from time import process_time

from replay import FIXED, board, pins, read, require, size
from three import OUT, pack, proof

GROUPS = {'Short': (5, 7, 9), 'Medium': (11, 13, 15, 17, 19, 21, 23),
          'Tall': (35, 41), 'Large': (63,)}


def instance(n, j, m, task, fills):
    """Generate the source for one minimal conflict at the claimed weight."""
    rows = task['input']['rows']
    p = size(n, j, m)
    board(rows, n, j, m, p)
    require(set(fills) == set(map(str, pins(rows))), 'wrong release list')
    palette = sorted({int(c)-1 for c in ''.join(rows) if c in '1234'})
    name = f'w{n}b{j}h{m}'
    yield f'namespace {name}\n'
    for y, row in enumerate(rows):
        yield f'-- {row}'
        yield f'def p{y} : Pins {n} := pins {pack(row,8)}'
        yield f'def f{y} (i : Fin {n}) : List Nat :='
        packed = []
        for x in range(n):
            data = fills.get(str(y*n+x), [])
            require(not data or len(data) == m, 'bad height')
            packed.append(str([pack(a,4) for a in data]))
        yield '  ([' + ',\n    '.join(packed)+'] : List (List Nat)).getD i.val []\n'
    word = '['+', '.join(f'p{i}' for i in range(m))+']'
    yield f'theorem impossible : ¬ (rect {n} {j}).can {word} := by'
    path = ', '.join(f'r{i}, e{i}' for i in range(m))
    yield f'  rintro ⟨w, ⟨u, init, {path}, last⟩, stop⟩'
    yield f'  change r{m-1} = w at last\n  subst w'
    yield from proof(n, task)
    yield f'\ntheorem realized : attained {n} {j} {m} {p} := by'
    yield f'  refine Fixed.witness (w := {word}) {palette} rfl ?_ (by decide) ?_ impossible ?_'
    yield '  · decide +kernel'
    yield '  · intro a mem'
    yield '    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
    yield '    rcases mem with ' + ' | '.join(['rfl']*m) + ' <;> decide +kernel'
    for y in range(m):
        yield ('  · ' if y == 0 else '    ') + f'apply Fixed.step f{y}'
        yield '    · decide +kernel'
    yield '    exact Fixed.done'
    yield f'\nend {name}\n'


def generate(group, heights, jobs, answers):
    """Select only the fixed cases listed by Widths.Inputs."""
    yield f"""import Strip.Fixed

/-!
# Explicit fixed-board witnesses at heights {', '.join(map(str, heights))}

Regenerate using formal/witness/fixed.py. The row digits are
least-significant first. All local units refer to the original trace.
-/
namespace Strip.{group}

open Grid ThreeRows

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
    for m in heights:
        for (n,j), hs in FIXED.items():
            if m in hs:
                key = f'{j}-{m}x{n}'
                yield from instance(n,j,m,jobs[key],answers[key])
    yield f'end Strip.{group}'


if __name__ == '__main__':
    start = process_time()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='create missing files')
    args = parser.parse_args()
    jobs, answers = read('resolution'), read('wide')
    for group, heights in GROUPS.items():
        payload = '\n'.join(generate(group, heights, jobs, answers)) + '\n'
        require(process_time()-start < 120, 'translation limit')
        target = OUT.with_name(group+'.lean')
        if args.write and not target.exists():
            with target.open('x', encoding='utf-8') as stream:
                stream.write(payload)
        else:
            require(target.read_bytes() == payload.encode('utf-8'), 'source differs')
        print(f'{group}: {payload.count("theorem realized")} fixed witnesses checked.')
