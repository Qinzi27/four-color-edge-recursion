"""Lookahead retry. Row-major finite upper certificates for short strips, plus independent lower checks."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from time import process_time
import argparse
import json
import sys

if __package__:
    from . import verify_grid_gap as direct
else:
    import verify_grid_gap as direct

# 0 outside, 1 unused, 2/3 satisfied pins 1/3, 4/5 still awaiting a tree.
# A tree byte is four times component ID (starting at 2) plus its outward label minus 1.
WALL, UNUSED = 0, 1
DYES = (1,3)
PORTS = tuple(permutations((1,2,3,4)))


def colour(v):
    """Return the symbol supplied to a new adjacent tree vertex."""
    if v == 0:
        return 2
    return ((v & 3)+1) if v >= 8 else DYES[v & 1]


@lru_cache(None)
def choices(north, west, eastwall, southwall):
    """List legal (south byte, east byte, pin reward), before assigning component IDs."""
    moves = []
    if north not in (4,5):
        if north < 8 and west < 8:
            moves.append((UNUSED,UNUSED,0))
        for pin in (2,3):
            c = colour(pin)
            if any((2 <= v <= 5 and c == colour(v)) or
                   (v >= 8 and c != colour(v)) for v in (north,west)):
                continue
            flag = 0 if max(north,west) >= 8 else 2
            if not (flag and eastwall and southwall):
                moves.append((pin+flag,pin+flag,1))
    if UNUSED not in (north,west):
        for up,left,down,right in PORTS:
            if (up,left) != (colour(north),colour(west)):
                continue
            if (eastwall and right != 2) or (southwall and down != 2):
                continue
            moves.append((7+down,7+right,0))
    return moves


def canon(f):
    """Normalize component names in order of first occurrence."""
    code = {}
    out = bytearray(f)
    for i,v in enumerate(f):
        if v >= 8:
            out[i] = code.setdefault(v//4, 8+4*len(code))+(v&3)
    return bytes(out)


# Look ahead without component information. Input north symbols 4,5 on the last
# unfinished column can still be satisfied horizontally in the current scan line.
REDUCE = bytes([v if v < 8 else 8+(v&3) for v in range(256)])
FLIP = bytes([v if v < 2 else v^1 if v < 8 else v^2 if v%2 == 0 else v for v in range(256)])
FIRST = bytes([0 if v in (0,1) or (v>=8 and v%2) else
               1 if v in (2,4) or (v>=8 and v%4==0) else 2 for v in range(256)])


@lru_cache(None)
def advance(options, north, previous_north_tree, end, floor):
    """Possible right-facing symbols in a relaxed completion of the next line."""
    result = set()
    for west in options:
        for down, right, _ in choices(north,west,end,floor):
            if previous_north_tree and north>=8 and west>=8 and down>=8:
                continue
            if floor and west in (4,5) and down<8:
                continue
            result.add(right)
    return tuple(sorted(result))


@lru_cache(200000)
def prefix(a, floor):
    """All ports of an unfinished prefix whose northern contacts are now fixed."""
    if not a:
        return (0,)
    return advance(prefix(a[:-1],floor),a[-1],len(a)>1 and a[-2]>=8,False,floor)


def possible(seq,end,floor):
    """At a pending tip allow satisfaction by an unprocessed right neighbor."""
    sym = seq[-1]
    if not end and sym in (4,5):
        sym -= 2
    return advance(prefix(seq[:-1],floor),sym,len(seq)>1 and seq[-2]>=8,end,floor)


def upper(w,h):
    """Max-plus transfer for a forest on the exposed vertices, with forgetting checks."""
    start = process_time()
    # A zero prefix is the north wall. The extra final byte is the east-facing port.
    current = {bytes(w+1):0}
    best, peak, history = 0,1,[]
    for y in range(h):
        for x in range(w):
            after = {}
            end, floor = x == w-1, y == h-1
            for f,score in current.items():
                north,west = f[x],f[-1]
                nt,wt = north//4 if north>=8 else 0, f[x-1]//4 if west>=8 else 0
                for down,right,bonus in choices(north if north<8 else 8+(north&3),
                                                west,end,floor):
                    row = bytearray(f)
                    row[-1] = 0 if end else right
                    if down >= 8:
                        if nt and nt == wt:
                            continue  # induced cycle
                        tag = nt or wt or w+2
                        if nt and wt:
                            for i in range(w):
                                if row[i]//4 == wt:
                                    row[i] = 4*nt+(row[i]&3)
                        row[x] = 4*tag+(down&3)
                        if west in (4,5):
                            row[x-1] -= 2
                    else:
                        if floor and west in (4,5):
                            continue
                        row[x] = down
                        if nt and not any(v//4 == nt for v in row[:-1]):
                            # Closed component cannot reach future sites. All unseen sites
                            # must be unused, with no other tree or unsatisfied pin exposed.
                            if all(v<4 for v in row[:-1]):
                                best = max(best,score+bonus)
                            continue
                    if not floor and not possible(bytes(row[:x+1]).translate(REDUCE),end,y==h-2):
                        continue
                    key = canon(row[:-1])+bytes([row[-1]])
                    if key.translate(FIRST).lstrip(b'\x00')[:1] == b'\x02':
                        key = key.translate(FLIP)
                    if score+bonus > after.get(key,-1):
                        after[key] = score+bonus
            current = after
            peak = max(peak,len(current))
            if peak>1600000 or process_time()-start>900:
                return dict(status="unknown", peak=peak, position=[x,y])
        history.append([len(current),best])
    for f,score in current.items():
        if 8 <= max(f) < 12 and 4 not in f and 5 not in f:
            best = max(best,score)
    return dict(status="completed", upper_proper=best, peak=peak, rows=history)


def short():
    """Build proper lower witnesses in the best available orientation, then compare."""
    data = []
    for w in (3,4,6,8,10):
        for h in {3:[3],4:[4],6:[15],8:[12],10:[12,15,18]}[w]:
            answer = upper(w,h)
            if h <= 4:
                assert answer["upper_proper"] == direct.tiny(w,h)["maximum"]
            else:
                m,n = (h,w) if w%3 == h%2 == 0 else (w,h)
                G,base = direct.graph(m,n)
                pins = direct.comb(m,n//3,0)
                assert direct.count(G,base,pins)[0] == 0
                hist = Counter(direct.count(G,base,pins,v)[0] for v in pins)
                assert min(hist)>0
                answer.update(lower=len(pins), deletions=dict(hist))
                if "upper_proper" in answer:
                    assert answer["upper_proper"] >= len(pins)
                    answer["difference"] = answer["upper_proper"]-len(pins)
            print(w,h,answer.get("upper_proper"),answer.get("lower"),answer["peak"],flush=True)
            data.append(dict(height=w,width=h,**answer))
    return data


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    args = p.parse_args()
    protocol = direct.ROOT/"docs/GRID_GAP_SHORT_PROTOCOL-2026-12-24.md"
    files = [Path(__file__),Path(direct.__file__),protocol, direct.ROOT/"docs/GRID_GAP_RETRY-2026-12-24.md"]
    result = dict(sha256={f.name:sha256(f.read_bytes()).hexdigest() for f in files},
                  python=sys.version.split()[0], cases=short())
    with args.out.open("x",encoding="utf-8") as output:
        json.dump(result,output,indent=2)
        output.write("\n")
