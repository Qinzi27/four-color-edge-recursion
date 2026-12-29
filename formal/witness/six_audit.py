#!/usr/bin/env python3
"""Check the open 8 by 8 corner independently with the bundled CaDiCaL.

The charged cells have indices 0..7 and an uncharged row and column
have index 8. Enumerate all 32 centre/neighbour patterns at each cell.
Use a sequential counter for the budget and check every positive model
by direct arithmetic. No Lean declarations or generated clauses are read.
A local model need not extend to a global board.
"""
from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def require(ok: bool, why: str) -> None:
    """Keep checks enabled in optimized Python."""
    if not ok:
        raise ValueError(why)


def expense(rim: bool, centre: int, u: int, d: int, l: int, r: int) -> int:
    """Return the minimal charge implied by the local pattern, or -1 if illegal."""
    v, h = u+d, l+r
    if centre:
        if h+v == 0:
            return -1
        return int(rim) + int(v == 1 or h == 1)
    if h+v == 0:
        return 2
    return int((h, v) in ((0, 2), (2, 0)))


def solve(exe: str, limit: int, sides: int) -> dict:
    """Decide existence with a given two-sided, one-sided or absent fork rule."""
    clauses = [[-82]]
    fresh = 82

    def var() -> int:
        """Allocate one fresh auxiliary variable."""
        nonlocal fresh
        fresh += 1
        return fresh

    def cell(i: int, j: int) -> int:
        """Variable 82 is constant false on the two padded axes."""
        return 82 if i < 0 or j < 0 else 9*i+j+1

    clauses.append([-cell(0, 0)])
    charges = []
    for i, j in product(range(8), repeat=2):
        c, u, d, l, r = cell(i, j), cell(i-1, j), cell(i+1, j), cell(i, j-1), cell(i, j+1)
        clauses.append([-c, -d, -r, -cell(i+1, j+1)])
        flags = [var(), var()]
        charges.extend(flags)
        clauses.append([-flags[1], flags[0]])
        for bits in product(range(2), repeat=5):
            premise = [-x if y else x for x, y in zip((c, u, d, l, r), bits, strict=True)]
            fee = expense(i == 0 or j == 0, *bits)
            if fee < 0:
                clauses.append(premise)
            elif fee:
                clauses.append(premise + [flags[fee-1]])
    for side in range(sides):
        for start in range(5):
            def at(i: int, j: int) -> int:
                """Read the same forbidden pattern in the requested orientation."""
                return cell(start+j, i) if side else cell(i, start+j)
            clauses.append([at(0, k) for k in range(5)] +
                           [-at(1, k) for k in range(5)] + [-at(2, 2)])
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
    result = {"limit": limit, "sides": sides, "satisfiable": proc.returncode == 10}
    if proc.returncode == 20:
        require("s UNSATISFIABLE" in proc.stdout, "missing negative status")
        return result
    model = {int(y) for line in proc.stdout.splitlines() if line.startswith("v ")
             for y in line.split()[1:] if int(y) != 0}
    require(len(model) == fresh and all(-x not in model for x in model), "inconsistent model")
    require(all(any(x in model for x in c) for c in clauses), "model fails clause")

    def tree(i: int, j: int) -> int:
        """Read the supplied nine-by-nine assignment with exterior padding."""
        return int(cell(i, j) in model)

    total = 0
    for i, j in product(range(8), repeat=2):
        fee = expense(min(i, j) == 0, tree(i, j), tree(i-1, j), tree(i+1, j),
                      tree(i, j-1), tree(i, j+1))
        require(fee >= 0, "isolated tree point")
        total += fee
    require(total <= limit, "model exceeds charge budget")
    result["charge"] = total
    result["rows"] = ["".join(str(tree(i, j)) for j in range(9)) for i in range(9)]
    return result


def main() -> None:
    """Probe the threshold and two relaxations of the hypotheses."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    require(bool(lean), "Lean 4.22.0 required")
    prefix = subprocess.check_output([lean, "--print-prefix"], text=True, cwd=Path(__file__).resolve().parents[1])
    exe = str(Path(prefix.strip()) / "bin" / "cadical")
    results = [solve(exe, k, s) for k, s in [(5, 2), (6, 2), (5, 1), (5, 0)]]
    require([r["satisfiable"] for r in results] == [False, True, True, True],
            "changed local threshold or failed relaxation")
    require(results[1]["charge"] == 6, "the positive control must meet the bound")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
