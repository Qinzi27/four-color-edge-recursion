"""Check the last-failure arithmetic independently of the Lean potentials.

No board or optimum is evaluated here. All candidate counts are inclusive.
"""
from argparse import ArgumentParser
from itertools import product
import json

from anchor_counts import require


def one_unit(run):
    """Exhaust the original fee words of total at most one.

    With a single 1 the only relevant original forbidden word is 0001000.
    Positions are zero based. The last loop includes the all-zero word.
    """
    legal = []
    for n in range(2 * run + 1):
        for position in range(n + 1):
            word = "".join("1" if i == position else "0" for i in range(n))
            if "0001000" not in word and "0" * run not in word:
                legal.append(word)
    longest = max(map(len, legal))
    require(longest == run + 2, (run, longest))
    return dict(longest=longest, count=len(legal),
                extremal=sorted(w for w in legal if len(w) == longest),
                block=longest + 1 + 2)


def possible(height, excess, run, block):
    """Try every fee allocation satisfying just the disjoint block minima."""
    budget = 34 - 3 * excess
    end = max(11, run + 2)
    span = height - 2 * end
    if span < 0:
        return True
    for a, b in product(range(14, budget - 13), repeat=2):
        middle = budget - a - b
        if middle < span // (run + 2) or middle < 2 * (span // block):
            continue
        return True
    return False


def report():
    words = {run: one_unit(run) for run in (8, 17)}
    require([w["block"] for w in words.values()] == [13, 22], "one-unit margins")
    # Exercise transitions on both sides of each threshold. A budget shortfall
    # persists at larger heights because each floor is nondecreasing.
    limits = {}
    for run, excess in product(words, (1, 2)):
        prefix = [m for m in range(23, 201) if possible(m, excess, run, words[run]["block"])]
        require(prefix == list(range(23, max(prefix)+1)), "nonmonotone")
        limits[run, excess] = max(prefix)
    require(limits == {(8, 1): 47, (8, 2): 31, (17, 1): 81, (17, 2): 56}, limits)
    anchor = max(limits[17, e] for e in (1, 2))
    original = [(m, 12*m-10+e) for m in [*range(23, 96, 2), 127] for e in range(1, 7)]
    remaining = [(m, p) for m, p in original if 36*m+2-3*p >= 26]
    keep = [(m, p) for m, p in remaining if m == anchor or m <= limits[8, p+10-12*m]]
    expected = [(m, 12*m-9) for m in [*range(23, 48, 2), 81]]
    expected += [(m, 12*m-8) for m in [23, 25, 27, 29, 31, 81]]
    require(keep == sorted(expected) and len(set(keep)) == 20, keep)
    require(len({m for m, _ in keep}) == 14, "height count")
    require((len(original), len(remaining), len(remaining)-len(keep)) == (228, 76, 56), "totals")
    # Only H3(23) <= 267 is needed. Including 268 would allow equality.
    jumps = {p: (338-310)-(p-244) for p in (266, 267, 268)}
    require(jumps == {266: 6, 267: 5, 268: 4}, "endpoint")
    return dict(scope="Index and budget checks only. All listed board tests remain open.",
                one_unit=words, limits={f"{r},{e}": m for (r, e), m in limits.items()},
                formula=keep, gap=[pair for pair in keep if pair != (23, 267)],
                jump_lower=jumps)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    data = report()
    if args.json:
        print(json.dumps(data, indent=2))
    else:
        print("PASS block thresholds 48 and 82, anchor 81, 20 formula and 19 gap counts. Arithmetic only.")
