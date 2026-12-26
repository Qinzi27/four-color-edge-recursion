"""Padded strip audit. Only the bridges at the unpadded end preserve the obstruction."""
from pathlib import Path
from time import process_time
from hashlib import sha256
import sys
import json
import argparse
if __package__:
    from . import grid_gap_palette as solver
else:
    import grid_gap_palette as solver


def run():
    """Test all declared orientations. Save counterexamples separately from claims."""
    deadline = process_time()+180
    cases = []
    for k in range(3,8):
        n = 3*k
        heights = (n+1+n%2,18*k-3,18*k+1,18*k+7) if k<7 else (18*k+13,)
        for m in heights:
            adj,base = solver.shared.graph(m,n)
            h = m-3
            for reflect in range(1+(k==7)):
                digest = sha256()
                nodes = 0
                for word in range(2**(k-1)):
                    pins = solver.shared.comb(h,k,word)
                    pins.update({h*n+3*j+1:2 for j in range(k)})
                    if reflect:
                        pins = {(m-1-i//n)*n+i%n:c for i,c in pins.items()}
                    assert len(pins)==2*k*m-7*k+2
                    full,spent = solver.witness(adj,base,pins,None,deadline)
                    nodes += spent
                    if word:
                        assert full is not None, (m,n,word)
                        solver.audit(m,n,pins,None,full)
                        digest.update(full)
                    else:
                        assert full is None, (m,n,word,"feasible")
                        for v in sorted(pins):
                            solution,spent = solver.witness(adj,base,pins,v,deadline)
                            nodes += spent
                            assert solution is not None, (m,n,word,v)
                            solver.audit(m,n,pins,v,solution)
                            digest.update(solution)
                upper = (2*m*n-m-n+4)//3
                assert len(pins)-upper==(m-4+2)//3-6*k+2
                cases.append(dict(m=m,n=n,reflected=bool(reflect),pins=len(pins),extra=k,
                                  feasible_mixed_or_bottom=(1<<(k-1))-1,nodes=nodes,
                                  lower_minus_upper=len(pins)-upper,
                                  witnesses_sha256=digest.hexdigest()))
    files = [Path(__file__),Path(solver.__file__),Path(solver.shared.__file__)]
    files += [solver.shared.ROOT/('docs/GRID_GAP_PALETTE'+suffix+'-2026-12-24.md')
              for suffix in ('_PROTOCOL','_RECHECK')]
    assert process_time()<=deadline
    return dict(sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in files},
                python=sys.version.split()[0],cases=cases,conflicts=len(cases),
                releases=sum(x["pins"] for x in cases),extra_releases=sum(x["extra"] for x in cases),
                feasible_controls=sum(x["feasible_mixed_or_bottom"] for x in cases))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    args = parser.parse_args()
    result = run()
    with args.out.open("x",encoding="utf-8") as out:
        json.dump(result,out,indent=2)
        out.write("\n")
    print({k:v for k,v in result.items() if k not in ("cases","sha256")})
