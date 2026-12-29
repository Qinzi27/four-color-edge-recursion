#!/usr/bin/env python3
"""Check the explicit Lean height ledger and its CSV rendering.

Rebuild each task from the original six possible weights, without using
the list generator from WeightChecks.lean. For transfers, check every
two-row step including its exact weight. This checks the indexing, not
the truth of outstanding upper bounds. Python 3.10+, no external packages.
"""
from __future__ import annotations

import argparse
import csv
from io import StringIO
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT.parent / "outputs" / "odd-18-coverage-2026-12-29.csv"


def require(ok: bool, reason: str) -> None:
    """Fail also under optimized Python."""
    if not ok:
        raise ValueError(reason)


def parse(src: str) -> list[tuple[int, int]]:
    """Read only the explicit pairs. Reject an unrecognised list expression."""
    rows = src.split("def rows : List (Nat × Nat) :=", 1)[1].split("def expand", 1)[0]
    pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", rows)]
    exact = "[" + ",".join(f"({m},{n})" for m, n in pairs) + "]"
    require(re.sub(r"\s+", "", rows) == exact, "unexpected row syntax")
    return pairs


def audit(rows: list[tuple[int, int]]) -> str:
    """Independently partition all 228 possible cases and tabulate them."""
    heights = [m for m in range(23, 96) if m % 2] + [127]
    require([m for m, _ in rows] == heights, "wrong heights or order")
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["height", "target_upper", "proved_upper", "excluded_pin_counts",
                     "transferred_to_127", "direct_checks_open", "open_count"])
    counts = [0, 0, 0]
    for m, n in rows:
        target = 12*m - 10
        excluded, sent, todo = [], [], []
        for p in range(target + 1, target + 7):
            fee = 36*m + 2 - 3*p
            if fee < 24:
                excluded.append(p)
                continue
            # Test all possible choices of short and long end pieces.
            possible = any(2*(m-a-b) <= 7*(fee-12-a//8-b//8)+14
                           for a in (1, 8) for b in (1, 8))
            if possible or m == 127:
                todo.append(p)
            else:
                sent.append(p)
                k, w = m, p
                while k != 127:
                    require(2*k+21*(w+10-12*k) > 172, "bad intermediate transfer")
                    k, w = k+2, w+24
                require(w-(12*127-10) == p-target, "changed excess")
        require(todo == list(range(target+1, target+n+1)) and n >= 0, "wrong slice")
        groups = [excluded, sent, todo]
        counts = [c+len(g) for c, g in zip(counts, groups, strict=True)]
        writer.writerow([m, target, 12*m-8, *(" ".join(map(str, g)) for g in groups), n])
    require(counts == [152, 25, 51], "partition changed")
    return out.getvalue()


def main() -> None:
    """Run positive and negative checks before comparing the archived CSV."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="create a new CSV exclusively")
    args = parser.parse_args()
    rows = parse((ROOT / "Strip" / "HeightLedger.lean").read_text(encoding="utf-8"))
    report = audit(rows)
    bad = [rows[1:], rows + rows[:1], rows[:-1] + [(127, 0)],
           [(m, n+int(m == 75)) for m, n in rows],
           [(m, n+int(m == 77)) for m, n in rows]]
    for case in bad:
        try:
            audit(case)
        except ValueError:
            continue
        raise ValueError("accepted a damaged ledger")
    if args.write:
        with REPORT.open("x", encoding="utf-8", newline="") as stream:
            stream.write(report)
    require(REPORT.read_bytes() == report.encode("utf-8"), "CSV drift")
    print("38 heights, 152 excluded, 25 transferred, 51 open, 5 negative controls")


if __name__ == "__main__":
    main()
