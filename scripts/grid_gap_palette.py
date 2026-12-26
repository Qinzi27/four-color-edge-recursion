"""Check padded odd grids by direct feasibility search and audit each actual witness."""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
from time import process_time
from collections import deque
import argparse
import json
import sys
if __package__:
    from . import verify_grid_gap as shared
else:
    import verify_grid_gap as shared


def witness(adj, base, pins, release, deadline):
    """Try colours in increasing order, propagating singleton domains to fixed point."""
    domains = base.copy()
    for v,c in pins.items():
        if v != release:
            domains[v] &= 1 << (c-1)
    nodes = 0

    def extend(d, work, start):
        nonlocal nodes
        nodes += 1
        if nodes > 300000 or (nodes % 1024 == 1 and process_time()>deadline):
            raise TimeoutError("unknown")
        while work:
            v = work.pop()
            if not d[v]:
                return None
            for u in adj[v]:
                if d[u] & d[v]:
                    d[u] &= ~d[v]
                    if not d[u]:
                        return None
                    if d[u].bit_count()==1:
                        work.append(u)
        for v in range(start,len(d)):
            if d[v].bit_count()>1:
                options = d[v]
                while options:
                    nxt = d.copy()
                    nxt[v] = options & -options
                    options &= options-1
                    result = extend(nxt,[v],v+1)
                    if result is not None:
                        return result
                return None
        return bytes(mask.bit_length() for mask in d)
    return extend(domains,[i for i,b in enumerate(domains) if b.bit_count()<2],0), nodes


def audit(m,n,pins,release,solution):
    """Check the returned colouring by grid coordinates, without the search adjacency."""
    assert len(solution)==m*n
    for i,c in enumerate(solution):
        y,x = divmod(i,n)
        assert 1<=c<=4 and (i==release or pins.get(i,c)==c)
        if x==0 or x==n-1 or y==0 or y==m-1:
            assert c!=2
        if x:
            assert c!=solution[i-1]
        if y:
            assert c!=solution[i-n]


def run():
    """Only fixed families in the companion protocol, with no guessed negatives."""
    deadline = process_time()+180
    cases = []
    for k in (3,4,5,6):
        n = 3*k
        for m in (n+1+n%2,18*k-3,18*k+1,18*k+7):
            adj,base = shared.graph(m,n)
            h = m-3
            for word in (0,sum(1<<i for i in range(1,k-1,2))):
                pins = shared.comb(h,k,word)
                extra = {h*n+3*j+1:2 for j in range(k)}
                pins.update(extra)
                assert len(pins)==2*k*m-7*k+2
                whole,nodes = witness(adj,base,pins,None,deadline)
                assert whole is None, (m,n,word,"feasible")
                digest = sha256()
                for v in sorted(pins):
                    solution,spent = witness(adj,base,pins,v,deadline)
                    nodes += spent
                    assert solution is not None, (m,n,word,v)
                    audit(m,n,pins,v,solution)
                    digest.update(solution)
                upper = (2*m*n-m-n+4)//3
                assert len(pins)-upper==(m-4+2)//3-6*k+2
                cases.append(dict(m=m,n=n,word=word,pins=len(pins),extra=len(extra),
                                  nodes=nodes,lower_minus_upper=len(pins)-upper,
                                  witnesses_sha256=digest.hexdigest()))
    protocol = shared.ROOT/"docs/GRID_GAP_PALETTE_PROTOCOL-2026-12-24.md"
    files = [Path(__file__),Path(shared.__file__),protocol]
    assert process_time()<=deadline
    return dict(sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in files},
                python=sys.version.split()[0], cases=cases, conflicts=len(cases),
                releases=sum(x["pins"] for x in cases), extra_releases=sum(x["extra"] for x in cases))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    params = parser.parse_args()
    result = run()
    with params.out.open("x",encoding="utf-8") as f:
        json.dump(result,f,indent=2)
        f.write("\n")
    print({k:v for k,v in result.items() if k!="cases"})
