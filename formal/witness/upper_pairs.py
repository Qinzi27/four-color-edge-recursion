"""Recompute the two reduced lists and the effect of the uniform grid bound.

The JSON option exports inclusive intervals. This program checks index
arithmetic only. Pending intervals have not been evaluated by this checker.
"""
import argparse
from ast import literal_eval
import json
from pathlib import Path

from anchor_counts import ranges, require

FORMAL = Path(__file__).resolve().parents[1]


def three():
    original = [*range(23,96,2),127]
    old = ranges(False)
    pairs = {(m,12*m-10+e) for m,es in old.items() for e in es}
    dropped = {(m,p) for m,p in pairs if 36*m+2-3*p < 26}
    removed = {(23,271),(25,295),(121,1447),(121,1448)}
    removed |= {(m,12*m-6) for m in [*range(23,38,2),121]}
    removed |= {(m,12*m-7) for m in [*range(23,48,2),121]}
    require(dropped == removed, "pruned counts")
    require(len(pairs) == 70 and len(pairs-dropped) == 43, "43-pair total")
    new = {}
    for m in old:
        kept = sorted(p for height,p in pairs-dropped if m == height)
        width = 2 if m == 121 else min(2,(158-2*m)//21)
        require(kept == list(range(12*m-9,12*m-9+width)), m)
        new[m] = [kept[0],kept[-1]]
    require(len(new) == 24 and len(original) == 38, "heights")
    top = {}
    for m in original:
        a = 12*m-10
        counts = list(range(a+1,a+7))
        require([36*m+2-3*p for p in counts] == [29,26,23,20,17,14], m)
        top[m] = dict(excluded=[a+3,a+6], residual=[a+1,a+2])
    return top, new


def two():
    code = (FORMAL/"witness/TwoSmall.lean").read_text(encoding="utf8")
    expected = literal_eval(code.split("def heights := ",1)[1].splitlines()[0])
    room = [0]
    # The optimum saving for disjoint windows can be computed independently
    # by conditioning on the last window, with idle rows also allowed.
    for n in range(1,501):
        room.append(max([room[-1]]+[room[n-k]+k-2 for k in (5,7,9) if k <= n]))
    result = {}
    for m in range(25,511,2):
        q,r = divmod(m-10,9)
        require(room[m-10] == 7*q+(5 if r >= 7 else 3 if r >= 5 else 1 if r >= 3 else 0), m)
        save = room[m-10] if m >= 31 else 0
        target = 34*(m//3)+(4 if m%3==2 else 2)
        cap = (34*m+6-save)//3
        if cap > target:
            result[m] = [target+1,cap]
    require(sorted(expected) == sorted(result) and len(expected) == 15, "two-colour list")
    require(sum(b-a+1 for a,b in result.values()) == 117, "117-pair total")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    top, reduced = three()
    upper = two()
    if args.json:
        print(json.dumps(dict(scope="Index arithmetic only. Endpoints inclusive.",
                              three_initial=top, three_pending=reduced,
                              two_conditional_pending=upper),indent=2))
    else:
        print("PASS 38 x 4 top counts, 24/43 residual, 15/117 conditional. Arithmetic only.")
