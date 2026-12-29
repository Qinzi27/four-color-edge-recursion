#!/usr/bin/env python3
"""Recompute the refined ledger from end charges and check the archived CSV.

Each height is an odd height in the original list. A transfer preserves
the excess, including at intermediate heights not in that list. Excluding
267 at height 23 is optional for the period implication alone. No row of
the CSV asserts that a requested board test has been evaluated.
"""
from __future__ import annotations

import argparse
import csv
from io import StringIO
from itertools import product
from pathlib import Path

from fee_audit import SOURCE, audit as potential, require

OUTPUT = Path(__file__).resolve().parents[2] / "outputs" / "odd-18-sharp-2026-12-29.csv"
ENDS = ((1, 6), (8, 8), (10, 9))


def generate() -> str:
    """Check the budgets before constructing the transfer partition."""
    proof = potential(SOURCE.read_text(encoding="utf-8"))
    s, t, p = proof["s"], proof["t"], proof["p"]
    require((s, t, p) == (3, 10, 21), "unexpected row estimate")
    require(min(t*q-s*a for a, q in ENDS) == 56, "endpoint correction")
    require(min(4*q-a for a, q in ENDS) == 23, "contraction correction")
    # Enumerate all fees available after trimming. Charging more than
    # the minimum at either end can only decrease the interior bound.
    for e, ends in product(range(1, 7), product(ENDS, repeat=2)):
        (a, x), (b, y) = ends
        budget = 32-3*e-x-y
        if budget < 0:
            continue
        n = 19*(budget//3)+16+4*(budget % 3)
        require(a+b+n+19*e <= 140, "invalid seventeen-row estimate")
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(["height", "target_upper", "proved_upper", "excluded_pins",
                     "via_127", "open_for_formula", "open_for_period_route"])
    totals = [0, 0, 0, 0]
    heights = []
    for m in [*range(23, 96, 2), 127]:
        target = 12*m-10
        groups = [[], [], [], []]
        for w in range(target+1, target+7):
            fee = 36*m+2-3*w
            if fee < 24:
                groups[0].append(w)
                continue
            allowed = any(s*(m-a-b) <= t*(fee-x-y)+p
                          for (a, x), (b, y) in product(ENDS, repeat=2))
            require(allowed == (3*m+30*(w-target) <= 229), "threshold mismatch")
            if allowed or m == 127:
                groups[2].append(w)
                if (m, w) != (23, 267):
                    groups[3].append(w)
                continue
            groups[1].append(w)
            k, v = m, w
            while k < 127:
                require(3*k+30*(v+10-12*k) > 229, "transfer failed")
                k, v = k+2, v+24
            require(k == 127 and v == 1514+w-target, "wrong terminal weight")
        require(sorted(sum(groups[:3], [])) == list(range(target+1, target+7)),
                "incomplete partition")
        if groups[2]:
            heights.append(m)
        totals = [a+len(g) for a, g in zip(totals, groups, strict=True)]
        writer.writerow([m, target, 12*m-8, *(" ".join(map(str, g)) for g in groups)])
    require(heights == [*range(23, 66, 2), 127], "wrong direct heights")
    require(totals == [152, 35, 41, 40], "wrong partition or onset list")
    return output.getvalue()


def main() -> None:
    """Use exclusive creation for the first run and exact comparison thereafter."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    payload = generate().encode("utf-8")
    if args.write:
        with OUTPUT.open("xb") as stream:
            stream.write(payload)
    require(OUTPUT.read_bytes() == payload, "ledger drift")
    print("38 heights, 152 excluded, 35 via 127, 41 open for the formula, 40 for the period route")


if __name__ == "__main__":
    main()
