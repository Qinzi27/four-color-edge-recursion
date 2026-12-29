"""Regenerate the nine-row end, with one verified colouring per release.

The packed rows and the elementary exclusion lemmas follow the conventions
of Strip.ThreeRows and Strip.Fixed. The refutation uses only propagation of
a forced colour from three forbidden colours. CaDiCaL 2.1.2 supplies
candidate fills. Its correctness is irrelevant to the Lean proofs.

Run with --check to compare the existing source with freshly regenerated
terms. Other CaDiCaL versions may choose different valid assignments.
The digit symbols 1 and 3 denote colours 0 and 2. A dot is unpinned.
The frame has colour 1. Each candidate is tested a second time against
the generated clauses before its packed word is emitted.
"""
from argparse import ArgumentParser
import subprocess
from pathlib import Path

rows = [
    '.......31313......',
    '1313131.....131313',
    '........313.......',
    '3131313....1313131',
    '........13........',
    '.3131313..13131313',
    '.13131313131313131',
    '..................',
    '131313131313131313',
]
width,height=18,len(rows)
if any(len(r)!=width for r in rows):
    raise ValueError('wrong width')
cells=[(i,j) for i in range(height) for j in range(width)]
fixed={(i,j):int(rows[i][j])-1 for i,j in cells if rows[i][j]!='.'}

def var(i,j,c):
    return 4*(i*width+j)+c+1

def outside(i,j):
    return i in (0,height-1) or j in (0,width-1)

def clauses():
    for i,j in cells:
        yield [var(i,j,c) for c in range(4)]
        for c in range(4):
            x=var(i,j,c)
            for b in range(c):
                yield [-x,-var(i,j,b)]
            if i:yield [-x,-var(i-1,j,c)]
            if j:yield [-x,-var(i,j-1,c)]
        if outside(i,j):yield [-var(i,j,1)]

def fill(p):
    if p not in fixed:return []
    codes=list(clauses())+[[var(i,j,c)] for (i,j),c in fixed.items() if (i,j)!=p]
    cnf=f'p cnf {len(cells)*4} {len(codes)}\n'+''.join(
        ' '.join(map(str,r))+' 0\n' for r in codes)
    a=subprocess.run(['cadical','-q'],input=cnf,capture_output=True,text=True,timeout=15)
    if a.returncode!=10:raise ValueError(('release',p))
    pos={int(w) for r in a.stdout.splitlines() if r.startswith('v ') for w in r.split()[1:] if int(w)>0}
    if not all(any((abs(x) in pos) == (x>0) for x in clause) for clause in codes):
        raise ValueError(('invalid colouring',p))
    f={(i,j):next(c for c in range(4) if var(i,j,c) in pos) for i,j in cells}
    return [sum(f[i,j]*4**j for j in range(width)) for i in range(height)]

def nearby(i,j):
    if i:yield (i-1,j),f'(Ne.symm (e{i}.1 {j}))'
    if i+1<height:yield (i+1,j),f'(e{i+1}.1 {j})'
    if j:yield (i,j-1),f'(Ne.symm (e{i}.2.1 {j-1} {j} rfl))'
    if j+1<width:yield (i,j+1),f'(e{i}.2.1 {j} {j+1} rfl)'

def border(i,j):
    if i==0:return f'(show r0 {j} ≠ 1 from (init {j}) ▸ Ne.symm (e0.1 {j}))'
    if i==height-1:return f'(stop {j})'
    return f'(e{i}.2.2.1 {j} (by decide))'

def deny():
    known={p:(c,f'(e{p[0]}.2.2.2 {p[1]} {c} rfl)') for p,c in fixed.items()}
    while True:
        prev=len(known)
        for i,j in cells:
            if (i,j) in known:continue
            bad={1:border(i,j)} if outside(i,j) else {}
            for q,e in nearby(i,j):
                if q in known:
                    c,reason=known[q]
                    bad[c]=f'(exclude {e} {reason})'
            if len(bad)<3:continue
            terms=' '.join(bad[c] for c in sorted(bad))
            x=f'(r{i} {j})'
            if len(bad)==4:
                yield f'  exact empty {x} {terms}'
                return
            c=next(k for k in range(4) if k not in bad)
            name=f'h{i}_{j}'
            known[i,j]=(c,name)
            yield f'  have {name} : r{i} {j} = {c} := only{c} {x} {terms}'
        if prev==len(known):raise ValueError('propagation incomplete')

def generate():
    yield '''import Strip.CapGap
import Strip.Fixed

/-!
# A seven-row end of weight 69

The last two rows complete the test board. Each entry of a release table
lists a full nine-row extension after erasing the pin in that column.
The nonextension proof propagates forced colours through the actual walk.
Regenerate with generate_cap.py.
-/
namespace Strip.ShortCap
open Grid ThreeRows CapRows
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
'''
    for i,r in enumerate(rows):
        num=sum((fixed.get((i,j),-1)+1)*8**j for j in range(width))
        yield f'-- {r}\nprivate def p{i} : Pins 18 := pins {num}'
        yield f'private def f{i} (j : Fin 18) : List Nat :='
        yield '  (['+',\n    '.join(str(fill((i,j))) for j in range(width))+'] : List (List Nat)).getD j.val []\n'
    yield 'private def board : Word := [p0,p1,p2,p3,p4,p5,p6,p7,p8]'
    yield 'private theorem impossible : ¬ M.can board := by'
    path=', '.join(f'r{i}, e{i}' for i in range(height))
    yield f'  rintro ⟨w, ⟨u, init, {path}, last⟩, stop⟩'
    yield '  change r8 = w at last\n  subst w'
    yield from deny()
    yield '''
private theorem minimal : M.minimal board := by
  have all : ∀ a ∈ board, Palette a [0,2] := by
    intro a h
    simp only [board,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨⟨[0,2],by decide,?_⟩,impossible,?_⟩
  · rintro c ⟨a,mem,i,pin⟩
    exact in_palette (all a mem) pin
  · change Fixed.Safe 2 [] board
    unfold board'''
    for y in range(height):
        yield f'    apply Fixed.step f{y}\n    · decide +kernel'
    yield '''    exact Fixed.done

theorem piece : CapGap.Piece 7 69 := by
  let u : Word := [p0,p1,p2,p3,p4,p5,p6]
  let v : Word := [p8]
  have l : Inside u := ⟨[p0,p1,p2,p3,p4,p5],p6,rfl,by decide +kernel⟩
  have r : Inside v := ⟨[],p8,rfl,by decide +kernel⟩
  have eq : join u v = board := by
    have e : space = p7 := by funext i; decide +revert +kernel
    simp [join,u,v,board,e]
  refine ⟨u,v,locked (by rw [eq]; exact minimal) l r ?_,rfl,?_⟩
  · rw [eq]; decide +kernel
  · unfold u; decide +kernel

end Strip.ShortCap'''
def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--out', type=Path, default=Path('Strip/ShortCap.lean'))
    args = parser.parse_args()
    source = '\n'.join(generate()) + '\n'
    if args.check:
        if args.out.read_text(encoding='utf-8') != source:
            raise ValueError(f'generated content differs from {args.out}')
    else:
        args.out.write_text(source, encoding='utf-8')


if __name__ == '__main__':
    main()
