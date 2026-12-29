"""Regenerate the width-18 colour refutations in first-visit order.

Run alongside check_e2.py with --cadical PATH --output NEW_DIRECTORY.
The reference search verifies every solver reply. Only a byte-identical
reproduction of its public report can produce a completed manifest.
Each file contains n k, the k original clauses without zero terminators,
then the solver's unmodified ASCII LRAT stream. No search code is changed.
"""

import argparse
from hashlib import sha256
import importlib
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

REFERENCE = "odd-e2-shapes-2026-12-29-r1.json"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def check_clauses(n, clauses):
    """Each block of four indicators represents one four-valued variable."""
    require(n > 0 and n % 4 == 0, "invalid indicator count")
    domains = set()
    for clause in clauses:
        require(clause and all(1 <= abs(lit) <= n for lit in clause),
                "empty or out-of-range original clause")
        if clause[0] > 0:
            block = (clause[0] - 1) // 4
            require(block not in domains and len(clause) <= 4 and
                    len(set(clause)) == len(clause) and
                    all((lit - 1) // 4 == block for lit in clause),
                    "invalid positive subdomain")
            domains.add(block)
        elif len(clause) != 1:
            require(len(clause) == 2 and clause[1] < 0, "invalid negative clause")
            a, b = -clause[0] - 1, -clause[1] - 1
            require((a // 4 == b // 4) != (a % 4 == b % 4),
                    "negative pair must agree in exactly one coordinate")
    require(len(domains) == n // 4, "missing positive subdomain")


def capture(search, solver, key, folder, cases, hints):
    rows, width, missing = key
    instance = search.Palette(rows, width, missing)
    raw = solver.source.read_bytes()
    require(instance.dimacs() == raw, "original solver input mismatch")
    n, k = instance.n, len(instance.clauses)
    check_clauses(n, instance.clauses)
    proof = solver.proof.read_bytes()
    require(proof.endswith(b"\n") and proof.isascii(), "expected ASCII LRAT ending in newline")
    header = f"{n} {k}\n".encode("ascii")
    lines = b"".join(b" ".join(s.split()[:-1]) + b"\n" for s in raw.splitlines()[1:])
    data = header + lines + proof
    index = len(cases)
    require(solver.totals["UNSAT"] == index + 1, "inconsistent UNSAT order")
    name = f"{index:04d}.txt"
    with (folder / name).open("xb") as out:
        out.write(data)
    cases.append(dict(index=index, visit=len(solver.cache)-1, filename=name,
                      rows=list(rows), width=width, missing=missing, n=n, k=k,
                      hints=hints, sha256=sha256(data).hexdigest(),
                      dimacs_sha256=sha256(raw).hexdigest(),
                      lrat_sha256=sha256(proof).hexdigest()))


def generate(search, compiler, cadical, reference, folder):
    cases = []
    original = search.Solver.possible

    def possible(solver, rows, width, missing):
        key = (rows, width, missing)
        fresh = key not in solver.cache
        previous = solver.totals["hints"]
        sat = original(solver, rows, width, missing)
        if fresh and not sat:
            capture(search, solver, key, folder, cases, solver.totals["hints"] - previous)
        return sat

    with patch.object(search.Solver, "possible", possible):
        report = search.run(compiler, cadical)
    require(encode(report) == reference, "public search report mismatch")
    totals = report["solver_counts"]
    require(len(cases) == totals["UNSAT"] == 2079, "incomplete refutation set")
    require(sum(row["hints"] for row in cases) == totals["hints"], "RUP hint count mismatch")
    manifest = dict(version=1, reference=REFERENCE, reference_sha256=sha256(reference).hexdigest(),
                    solver_counts=totals, solver_transcript_sha256=report["solver_transcript_sha256"],
                    cases=cases)
    (folder / "manifest.json").write_bytes(encode(manifest))
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent,
                        help="directory containing the reference check_e2.py")
    parser.add_argument("--cadical", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, help="C++17 compiler, defaults to c++ on PATH")
    parser.add_argument("--output", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    require(not args.output.exists() and not args.output.is_symlink(), "output already exists")
    source = args.source.resolve()
    require((source / "check_e2.py").is_file(), "use --source to locate check_e2.py")
    compiler = args.compiler or shutil.which("c++")
    require(compiler, "a C++17 compiler is required")
    reference = (source.parents[2] / "outputs" / REFERENCE).read_bytes()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(source))
    search = importlib.import_module("check_e2")
    require(search.HERE == source, "wrong search module")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.output.parent) as tmp:
        folder = Path(tmp)
        totals = generate(search, compiler, args.cadical, reference, folder)
        args.output.mkdir()
        for item in sorted(folder.iterdir()):
            item.rename(args.output / item.name)
    print("PASS", json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
