#!/usr/bin/env python3
"""Reproduce the 14 whole-board SAT experiments for the 31-unit budget.

Requires Python 3.10+, Lean 4.22.0 with CaDiCaL 2.1.2, and C++17.
The only companion file is the independent streaming checker rup.cpp.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HEIGHTS = (81, 47, *range(23, 47, 2))
CAPS = (7, 9, 13, 13, 7)
SOLVER = ("--plain", "--lrat", "--no-binary", "-q")


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def fee(bits, rim):
    """LocalNine.charge in the order centre, L R U D, UL UR DL DR."""
    x, l, r, u, d, ul, ur, dl, dr = bits
    h, v = l+r, u+d
    bends = l*u*ul + r*u*ur + l*d*dl + r*d*dr
    if x:
        return int(rim) + 2 - h - v + h*v
    if h+v == 0:
        return 2
    return max(h+v-1-bends, 0)


def cubes(words):
    """Merge neighbouring binary cubes. Digit two is a wildcard."""
    while words:
        merged, used = set(), set()
        for word in words:
            for i, bit in enumerate(word):
                if bit != 0:
                    continue
                other = word[:i] + (1,) + word[i+1:]
                if other in words:
                    used.update((word, other))
                    merged.add(word[:i] + (2,) + word[i+1:])
        yield from words - used
        words = merged


@lru_cache(None)
def rules(rim):
    """Only force lower bounds. Check the compressed table at all 512 inputs."""
    table = {w: fee(w, rim) for w in product(range(2), repeat=9)}
    terms = []
    for k in (3, 2, 1):
        for cube in sorted(cubes({w for w, v in table.items() if v >= k})):
            pattern = [(i, x) for i, x in enumerate(cube) if x != 2]
            if any(v == k and all(w[i] == x for i, x in pattern) for w, v in table.items()):
                terms.append((k, pattern))
    for word, value in table.items():
        forced = max((k for k, pat in terms if all(word[i] == x for i, x in pat)), default=0)
        require(forced == value, "incorrect fee compression")
    return terms


def parts(n, k):
    """All weak compositions of n into k parts."""
    if k == 1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in parts(n-i, k-1):
            yield (i, *tail)


def encode(m: int) -> tuple[int, int, bytes]:
    """Generate one CNF. Rows and columns are one-based in the chosen orientation."""
    require(m in HEIGHTS, "unplanned height")
    clauses, ids = [], {}
    rows, cols = range(1, m+1), range(1, 19)

    def var(*key):
        return ids.setdefault(key, len(ids)+1)

    def clause(*lits):
        if 1 not in lits and all(-x not in lits for x in lits):
            clauses.append(list(dict.fromkeys(x for x in lits if x != -1)))

    require(var("true") == 1, "constant index")
    clauses.append([1])

    def tree(i, j):
        return var("tree", i, j) if 1 <= i <= m and 1 <= j <= 18 else -1

    def pay(i, j, k):
        return var("fee", i, j, k)

    def rim(i, j):
        return i in (1, m) or j in (1, 18)

    def near(i, j):
        return ((i-1, j), (i+1, j), (i, j-1), (i, j+1))

    for i, j in product(rows, cols):
        bits = [tree(i,j), tree(i,j-1), tree(i,j+1), tree(i-1,j), tree(i+1,j),
                tree(i-1,j-1), tree(i-1,j+1), tree(i+1,j-1), tree(i+1,j+1)]
        for k, pattern in rules(rim(i, j)):
            clause(*(-bits[n] if b else bits[n] for n, b in pattern), pay(i,j,k))
        for k in (2, 3):
            clause(-pay(i,j,k), pay(i,j,k-1))

    @lru_cache(None)
    def colour(*key):
        domain = [var(*key, i) for i in range(4)]
        clause(*domain)
        for x, y in combinations(domain, 2):
            clause(-x, -y)
        return domain

    def same(p, q, *guard):
        for x, y in zip(p, q, strict=True):
            clause(*guard, -x, y)
            clause(*guard, x, -y)

    def different(p, q, *guard):
        for x, y in zip(p, q, strict=True):
            clause(*guard, -x, -y)

    def pin(i, j):
        return colour("pin", i, j)

    def contact(i, j):
        return var("contact", i, j)

    # Each release has its own witness. Reflect both pairs across both axes.
    reads = {}
    for r, c in product((False, True), repeat=2):
        def reflect(i, j):
            return (m+1-i if r else i, 19-j if c else j)
        reads[reflect(7, 1)] = reflect(8, 1)
        reads[reflect(7, 15)] = reflect(7, 16)
    released = set(reads.values())
    require(len(reads) == len(released) == 8, "release count")

    for i, j in product(rows, cols):
        t, f = tree(i,j), contact(i,j)
        clause(-f, -t)
        clause(-f, -pin(i,j)[0], var("missing3"))
        clause(-f, -pin(i,j)[3], -var("missing3"))
        need = rim(i,j) or (i,j) in released
        if need:
            alt = colour("release", i, j)
            different(alt, pin(i,j), -f)
        if rim(i,j):
            clause(-f, -pin(i,j)[0])
            clause(-f, -alt[0])
        edges = []
        for y, z in near(i,j):
            if tree(y,z) == -1:
                edges.append([1, -1, -1, -1])
                continue
            edges.append(colour("edge", *sorted([(i,j), (y,z)])))
            clause(-t, tree(y,z), contact(y,z))
            same(edges[-1], pin(y,z), -t, tree(y,z))
            if (i,j) < (y,z):
                different(pin(i,j), pin(y,z), -f, -contact(y,z))
            if need:
                different(alt, pin(y,z), -f, -contact(y,z))
        for e, b in combinations(edges, 2):
            different(e, b, -t)

    for i, j in product((1, m), (1, 18)):
        clause(-tree(i,j))
    for (i,j), (y,z) in sorted(reads.items()):
        q = colour("neighbour", i, j, y, z)
        different(q, colour("release", y, z), -contact(y,z))
        for u, v in near(i,j):
            if (u,v) == (y,z):
                continue
            if tree(u,v) == -1:
                clause(-q[0])
            else:
                different(q, pin(u,v), -contact(u,v), -contact(y,z))

    def pair(p, q):
        t = var("pair", p, q)
        clause(-t, tree(*p))
        clause(-t, tree(*q))
        clause(t, -tree(*p), -tree(*q))
        return t

    for i in range(2, m-1):
        clause(*(pair((i,j), (i+1,j)) for j in cols))
    for j in range(2, 17):
        clause(*(pair((i,j), (i,j+1)) for i in rows))

    def corner(index):
        cells = sorted(product(range(1,12), range(1,10)), key=max)
        require(all(max(p) <= 8 for p in cells[:64]), "bad corner order")
        return [(m+1-i if index//2 else i, 19-j if index%2 else j) for i,j in cells]

    groups = [corner(t) for t in range(4)] + [list(product(range(12, m-10), cols))]
    require(sorted(p for group in groups for p in group) == list(product(rows, cols)),
            "bad partition")

    def totals(t, cells, cap):
        """One-direction unary threshold sums with forbidden overflow."""
        def combine(left, right, start, end):
            result = [1] + [var("sum", t, start, end, k)
                            for k in range(1, min(cap, len(left)+len(right)-2)+1)]
            for i, x in enumerate(left):
                for j, y in enumerate(right[:cap+2-i]):
                    if i+j:
                        clause(-x, -y, result[i+j] if i+j <= cap else -1)
            for k in range(2, len(result)):
                clause(-result[k], result[k-1])
            return result

        def tree_sum(i, j):
            if j == i+1:
                return [1] + [pay(*cells[i], k) for k in range(1,4)]
            mid = (i+j)//2
            return combine(tree_sum(i, mid), tree_sum(mid, j), i, j)

        if t < 4:
            inner = tree_sum(0, 64)
            clause(inner[6])
            return combine(inner, tree_sum(64, len(cells)), 0, len(cells))
        return tree_sum(0, len(cells))

    totals_by_group = [totals(t, group, CAPS[t]) for t, group in enumerate(groups)]

    def reaches(t, k):
        g = totals_by_group[t]
        return g[k] if k < len(g) else -1

    # Put the cheaper end first, with its cheaper half to the left.
    for i in range(1,14):
        clause(-reaches(0,i), reaches(1,i))
        clause(-reaches(0,i), -reaches(1,16-i))
    # 31 - 4*6 = 7 extra units. Forbid every distribution of eight.
    for vector in parts(8,5):
        clause(*(-reaches(t, v+(6 if t < 4 else 0)) for t,v in enumerate(vector) if v))
    text = f"p cnf {len(ids)} {len(clauses)}\n"
    text += "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)
    return len(ids), len(clauses), text.encode("ascii")



def checker_controls(checker: Path, work: Path):
    """Require one valid proof, then two distinct verifier rejections."""
    sample = work / "control.cnf"
    sample.write_bytes(b"p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n")
    proof = b"5 -2 0 3 4 0\n6 1 0 5 1 0\n7 0 6 5 2 0\n"
    errors = []
    for data, expected in [
        (proof, None),
        (proof.replace(b"5 -2 0 3 4 0", b"5 -2 0 3 3 0"), "no propagation conflict"),
        (proof.split(b"7 0")[0], "missing empty clause"),
    ]:
        run = subprocess.run([checker, sample], input=data+b"s UNSATISFIABLE\n", capture_output=True)
        if expected is None:
            require(run.returncode == 0 and json.loads(run.stdout)["additions"] == 3,
                    "valid control failed")
        else:
            require(run.returncode == 1 and expected in run.stderr.decode(),
                    "negative control failed")
            errors.append(expected)
    return errors


def verify(m, exe, checker, work):
    """Hash the solver stream while sending it to the independent verifier."""
    variables, clauses, data = encode(m)
    cnf = work / f"board-{m}.cnf"
    cnf.write_bytes(data)
    digest = hashlib.sha256()
    size = 0
    with subprocess.Popen([exe, *SOLVER, cnf, "-"], stdout=subprocess.PIPE) as solver:
        with subprocess.Popen([checker, cnf], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as check:
            try:
                while chunk := solver.stdout.read(262144):
                    size += len(chunk)
                    digest.update(chunk)
                    check.stdin.write(chunk)
                check.stdin.close()
                stats = check.stdout.read()
                require(solver.wait() == 20, f"solver did not refute height {m}")
                require(check.wait() == 0, f"checker rejected height {m}")
            except BaseException:
                solver.kill()
                check.kill()
                raise
    cnf.unlink()
    count = json.loads(stats)
    require((count["variables"], count["clauses"]) == (variables, clauses),
            "checker dimensions disagree")
    print(f"verified m={m} with {count['hints']} hints", file=sys.stderr, flush=True)
    return dict(height=m, pins=12*m-9, cnf_sha256=hashlib.sha256(data).hexdigest(),
                stream_sha256=digest.hexdigest(), stream_bytes=size, **count)


def main():
    """Compute a deterministic JSON report in the fixed plan order."""
    from concurrent.futures import ThreadPoolExecutor

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--jobs", type=int, choices=(1,2,3,4), default=1)
    parser.add_argument("--check", type=Path, help="compare the new report with this JSON")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    compiler = shutil.which(args.cxx)
    require(lean is not None and compiler is not None, "Lean and C++17 required")
    version = subprocess.check_output([lean, "--version"], text=True)
    require("version 4.22.0," in version, "expected Lean 4.22.0")
    prefix = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
    exe = Path(prefix) / "bin" / "cadical"
    require(subprocess.check_output([exe, "--version"], text=True).strip() == "2.1.2",
            "unexpected bundled solver")
    source = Path(__file__).resolve()
    cpp = source.with_name("rup.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = work / "rup"
        subprocess.run([compiler, "-std=c++17", "-O3", str(cpp), "-o", str(checker)], check=True)
        negative = checker_controls(checker, work)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(lambda m: verify(m, exe, checker, work), HEIGHTS))
    report = dict(width=18, budget=31, heights=list(HEIGHTS), caps=list(CAPS),
                  lean="4.22.0", cadical="2.1.2", options=list(SOLVER),
                  source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                 for p in (source, cpp)},
                  negative_controls=negative, results=results,
                  totals={k: sum(r[k] for r in results)
                          for k in ("variables", "clauses", "additions", "deletions",
                                    "hints", "stream_bytes")})
    if args.check:
        require(report == json.loads(args.check.read_text()), "experiment record differs")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
