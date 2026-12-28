"""Emit original-orientation words and explicit release pictures for Lean.

All generated terms are ordinary data with proofs by kernel reduction.
There is no search. The proof of a splice checks every prescribed cell,
ordinary edge, fixed endpoint and extra loop edge on the actual words.
"""
from argparse import ArgumentParser
from time import process_time

from replay import FAMILY, cases, check_cases, cuts, pins, read, require
from three import OUT, pack

GROUPS = {'Stairs': ['stairs15', 'three15', 'three18'],
          'Combs': ['comb18r0', 'comb18r1', 'comb18r2']}


def blocks(words):
    """The forward word used for the completion proof, even for three15."""
    yield """import Strip.ThreeRows

/-! The shared, unflipped pin words used in cuts and completions. -/
namespace Strip.Blocks
open Grid ThreeRows
"""
    for name, parts in words.items():
        n = FAMILY[name][0]
        yield f'namespace {name}'
        for symbol, segment in zip('adz', parts, strict=True):
            yield f'def {symbol} : List (Pins {n}) := ['
            yield ',\n'.join(f'  -- {row}\n  pins {pack(row,8)}' for row in segment)+']'
        yield f'end {name}\n'
    yield 'end Strip.Blocks'


def picture(rows, h, l, z, left, marked, bridge, loop):
    """Split a real colouring into prefix, marked, bridge, loop and suffix."""
    sizes = [h+l*(left+marked*(1-left)), l*left, l*bridge, l*loop, z]
    require(sum(sizes) == len(rows), 'segment lengths')
    i, parts = 0, []
    for length in sizes:
        parts.append(str([pack(row,4) for row in rows[i:i+length]]))
        i += length
    return '⟨'+', '.join(parts)+'⟩'


def entry(parts, fills, limit, symbol, y, x):
    """Each occupied position has every needed case, blanks have no duties."""
    a,d,z = parts
    h,l,t,n = len(a),len(d),len(z),len(a[0])
    if dict(zip('adz', parts, strict=True))[symbol][y][x] not in '1234':
        return '([], [])' if symbol == 'd' else '[]'

    def seq(left):
        records = []
        middle = symbol == 'd'
        for count in range(0 if middle else 1, limit+1):
            if middle:
                label = f'middle/{left}/{count}'
                start = h + left*l
            else:
                label = f'outside/{count}'
                start = 0 if symbol == 'a' else h+count*l
            release = str((start+y)*n+x)
            sol = fills[label][release]
            records.append(picture(sol,h,l,t,left,middle,limit==2 and count>0,count==limit))
        return '['+', '.join(records)+']'
    return '('+seq(0)+', '+seq(1)+')' if symbol=='d' else seq(0)


def family(name, parts, fills):
    """Exhaust all released rows by list induction, each column by decision."""
    n,j,*_ = FAMILY[name]
    a,d,z = parts
    limit = 2 if name.startswith('comb') else 1
    pal = sorted({int(c)-1 for c in ''.join(a+d+z) if c in '1234'})
    yield f'namespace {name}\nopen Blocks.{name}\n'
    for symbol, segment in zip('adz',parts,strict=True):
        typ = 'Duo' if symbol == 'd' else 'List Record'
        for y in range(len(segment)):
            yield f'def f{symbol}{y} (i : Fin {n}) : {typ} :='
            yield '  (['+',\n    '.join(entry(parts,fills,limit,symbol,y,x)
                for x in range(n))+f'] : List ({typ})).getD i.val '+(
                    '([], [])\n' if symbol=='d' else '[]\n')
    yield f'theorem certificate : Wide.Certificate (rect {n} {j}) a d z := by'
    yield f'  refine ⟨⟨{pal}, by decide, ?_⟩, Cuts.{name}.cut, ?_, ?_, ?_⟩'
    yield '  · rintro c ⟨p, mem, i, pin⟩'
    yield '    refine ThreeRows.in_palette ?_ pin'
    yield '    simp only [a, d, z, List.cons_append, List.nil_append, List.mem_cons,'
    yield '      List.not_mem_nil, or_false] at mem'
    yield '    rcases mem with '+' | '.join(['rfl']*len(a+d+z))+' <;> decide +kernel'
    params = [
        ('Outer','v d z','outerOK','outer_sound'),
        ('Middle','a d v z','middleOK','middle_sound'),
        ('Outer','a d v','outerOK','outer_sound')]
    for symbol, segment, (goal, args, check, sound) in zip('adz',parts,params,strict=True):
        yield f'  · change Every {j} (fun v => Seam.{goal} (rect {n} {j}) {args}) [] {symbol}'
        for y in range(len(segment)):
            yield f'    refine Splice.step (fun v => {check} {args}) f{symbol}{y} ?_ ?_ ?_'
            yield f'    · intro v b h; exact {sound} h'
            yield '    · decide +kernel'
        yield '    exact Splice.done'
    yield '\ntheorem template : Widths.Template '+' '.join(map(str,FAMILY[name]))+' :='
    yield '  ⟨a, d, z, certificate, rfl, rfl, by decide +kernel, by decide +kernel⟩'
    yield f'\nend {name}\n'


def release_module(group, words, answers):
    yield f"""import Strip.Cuts
import Strip.Splice
import Strip.Widths

/-! Explicit release traces from the frozen archives. See repeats.py. -/
namespace Strip.{group}

open Grid Splice

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
"""
    for name in GROUPS[group]:
        yield from family(name,words[name],answers[name]['fills'])
    yield f'end Strip.{group}'


def generate():
    """Replay each case in its original orientation before serialising."""
    jobs, answers = read('resolution'), read('wide')
    words, totals = {}, dict(fillings=0,seams=0)
    for name,spec in FAMILY.items():
        a,d,z = cuts(name,jobs,answers[name]['reject'],spec)
        words[name] = (a,d,z)
        for key,rows,eligible,loops in cases(a,d,z,2 if name.startswith('comb') else 1):
            check_cases(rows,eligible,loops,answers[name]['fills'][key],totals)
    require(totals == dict(fillings=1334,seams=1122), 'incomplete cases')
    yield 'Blocks', blocks(words)
    for group in GROUPS:
        yield group, release_module(group,words,answers)


if __name__ == '__main__':
    start = process_time()
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='create missing Lean files')
    opts = cli.parse_args()
    for stem, lines in generate():
        data = ('\n'.join(lines)+'\n').encode('utf-8')
        require(process_time()-start < 120 and len(data)<2**24,'translation budget')
        dest = OUT.with_name(stem+'.lean')
        if opts.write and not dest.exists():
            with dest.open('xb') as out:
                out.write(data)
        require(dest.read_bytes()==data, 'translation differs: '+stem)
        print(stem, len(data), 'bytes checked')
