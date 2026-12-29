#!/usr/bin/env python3
"""Audit the central crossing independently using one global charge counter.

The first eleven rows pay. Row twelve only supplies neighbours and square
constraints. The central edge may be in any of the first eight rows.
Both corner lower bounds are checked on the models, with no corner
lower bound supplied to the solver. No Lean proof or trace is read.
"""
from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from six_audit import expense, require


def solve(exe: str, limit: int, crossing: bool) -> dict:
    """Decide the budget with or without a central edge in the first eight rows."""
    clauses = [[-217]]
    fresh = 217

    def var() -> int:
        nonlocal fresh
        fresh += 1
        return fresh

    def cell(i: int, j: int) -> int:
        """Use one-based coordinates with variable 217 for exterior padding."""
        return 18*(i-1)+j if 1 <= i <= 12 and 1 <= j <= 18 else 217

    clauses.extend([[-cell(1, 1)], [-cell(1, 18)]])
    if crossing:
        edges = []
        for i in range(1, 9):
            edge = var()
            a, b = cell(i, 9), cell(i, 10)
            clauses.extend([[-edge, a], [-edge, b], [edge, -a, -b]])
            edges.append(edge)
        clauses.append(edges)
    charges = []
    for i, j in product(range(1, 12), range(1, 19)):
        c, u, d, l, r = cell(i, j), cell(i-1, j), cell(i+1, j), cell(i, j-1), cell(i, j+1)
        if j < 18:
            clauses.append([-c, -d, -r, -cell(i+1, j+1)])
        flags = [var(), var()]
        charges.extend(flags)
        clauses.append([-flags[1], flags[0]])
        for bits in product(range(2), repeat=5):
            premise = [-x if y else x for x, y in zip((c, u, d, l, r), bits, strict=True)]
            fee = expense(i == 1 or j in (1, 18), *bits)
            if fee < 0:
                clauses.append(premise)
            elif fee:
                clauses.append(premise + [flags[fee-1]])
    for side, starts in enumerate((14, 5, 5)):
        for start in range(1, starts+1):
            def at(depth: int, offset: int) -> int:
                if side == 0:
                    return cell(depth, start+offset)
                return cell(start+offset, depth if side == 1 else 19-depth)
            clauses.append([at(1, k) for k in range(5)] +
                           [-at(2, k) for k in range(5)] + [-at(3, 2)])
    old = []
    for x in charges:
        new = [var() for _ in range(min(len(old)+1, limit+1))]
        clauses.append([-x, new[0]])
        for k, y in enumerate(old):
            clauses.append([-y, new[k]])
            if k+1 < len(new):
                clauses.append([-x, -y, new[k+1]])
        old = new
    clauses.append([-old[-1]])
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp) / "window.cnf"
        src.write_text(f"p cnf {fresh} {len(clauses)}\n" +
                       "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
        proc = subprocess.run([exe, "-q", str(src)], capture_output=True, text=True, timeout=60)
    require(proc.returncode in (10, 20), "indeterminate solver status")
    result = {"limit": limit, "crossing": crossing, "satisfiable": proc.returncode == 10}
    if proc.returncode == 20:
        require("s UNSATISFIABLE" in proc.stdout, "missing negative status")
        return result
    require("s SATISFIABLE" in proc.stdout, "missing positive status")
    model = {int(y) for line in proc.stdout.splitlines() if line.startswith("v ")
             for y in line.split()[1:] if int(y) != 0}
    require(len(model) == fresh and {abs(x) for x in model} == set(range(1, fresh+1)), "inconsistent model")
    require(all(any(x in model for x in c) for c in clauses), "model fails clause")

    rows = ["".join("1" if i*18+j+1 in model else "0" for j in range(18)) for i in range(12)]
    total = check_rows(rows, crossing)
    paid = sum(flag in model for flag in charges)
    require(total <= paid <= limit, "model exceeds budget or underpays")
    result.update(charge=total, rows=rows)
    return result


def check_rows(rows: list[str], crossing: bool) -> int:
    """Check geometry on strings and recompute the minimal expense independently."""
    require(rows[0][0] == rows[0][-1] == "0", "occupied corner")
    require(any(row[8:10] == "11" for row in rows[:8]) == crossing,
            "unexpected crossing in relaxed witness or missing crossing")
    columns = ["".join(col) for col in zip(*rows, strict=True)]
    for lines, n in [(rows, 14), (columns, 5), (columns[::-1], 5)]:
        for start in range(n):
            require((lines[0][start:start+5], lines[1][start:start+5], lines[2][start+2])
                    != ("00000", "11111", "1"), "forbidden boundary fork")
    total = west = east = 0
    padded = ["0"*20] + ["0"+row+"0" for row in rows]
    for i, j in product(range(1, 12), range(1, 19)):
        require(padded[i][j:j+2] != "11" or padded[i+1][j:j+2] != "11", "tree square")
        fee = expense(i == 1 or j in (1, 18), int(padded[i][j]), int(padded[i-1][j]),
                      int(padded[i+1][j]), int(padded[i][j-1]), int(padded[i][j+1]))
        require(fee >= 0, "isolated tree point")
        total += fee
        if i <= 8 and j <= 8:
            west += fee
        if i <= 8 and j >= 11:
            east += fee
    require(west >= 6 and east >= 6, "corner lower bound violated")
    return total


def main() -> None:
    """Probe the threshold and a relaxation of the hypotheses."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    require(bool(lean), "Lean 4.22.0 required")
    prefix = subprocess.check_output([lean, "--print-prefix"], text=True, cwd=Path(__file__).resolve().parents[1])
    exe = str(Path(prefix.strip()) / "bin" / "cadical")
    results = [solve(exe, k, s) for k, s in [(13, True), (14, True), (13, False)]]
    require([r["satisfiable"] for r in results] == [False, True, True],
            "changed local threshold or failed relaxation")
    require(results[1]["charge"] == 14, "the positive control must meet the bound")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
