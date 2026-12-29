"""Cross-check BoardCheck against direct projections of four-colour grids.

Exhaust all partial boards with positive area at most four. The projection
oracle first constructs the legal total colourings. It has no row automaton.
The executable Lean comparison is a test, separate from the kernel proofs.
"""
import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = """import Strip.BoardCheck
open Strip.Grid Strip.BoardCheck

def decode (n m code : Nat) : List (Pins n) :=
  (List.range m).map fun r i =>
    let digit := code / 5^(n*r+i.val) % 5
    if h : digit < 4 then some ⟨digit,h⟩ else none

def main : IO Unit := do
  for n in [1:5] do
    for m in [1:5] do
      if n*m > 4 then continue
      for j in [0:5] do
        let mut line := ""
        for k in [:5^(n*m)] do
          let w := decode n m k
          line := line.push (if minimal j w then '1' else '0')
        for h in [:n*m+1] do
          line := line.push (if empty n j m h h then '1' else '0')
        IO.println s!"{n} {m} {j} {line}"
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expected(n, m):
    area = n*m
    edges, border = [], set()
    for a in range(area):
        y, x = divmod(a, n)
        if x:
            edges.append((a-1, a))
        if y:
            edges.append((a-n, a))
        if x in (0, n-1) or y in (0, m-1):
            border.add(a)
    possible = set()
    for full in product(range(4), repeat=area):
        if any(full[a] == 1 for a in border) or any(full[a] == full[b] for a, b in edges):
            continue
        for mask in range(1 << area):
            possible.add(tuple(c if (mask >> i) & 1 else 4 for i, c in enumerate(full)))
    answers = [list() for _ in range(5)]
    sizes = [set() for _ in range(5)]
    for k in range(5**area):
        w = tuple(k // 5**i % 5 for i in range(area))
        pins = [i for i, c in enumerate(w) if c != 4]
        count = len(set(w) - {4})
        blocked = w not in possible and all(
            w[:i] + (4,) + w[i+1:] in possible for i in pins)
        for j in range(5):
            ok = blocked and count <= j
            answers[j].append("1" if ok else "0")
            if ok:
                sizes[j].add(len(pins))
    for j in range(5):
        flags = "".join("0" if h in sizes[j] else "1" for h in range(area+1))
        yield f"{n} {m} {j} {''.join(answers[j])}{flags}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    lean = shutil.which(parser.parse_args().lean)
    require(lean, "Lean 4.22.0 required")
    lean = os.path.abspath(lean)
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        env = dict(os.environ, LEAN_PATH=str(d))
        env.pop("LEAN_SRC_PATH", None)
        shutil.copyfile(ROOT/"lean-toolchain", d/"lean-toolchain")
        (d/"Strip").mkdir()
        for module in ("Grid", "BoardCheck"):
            file = f"Strip/{module}.lean"
            shutil.copyfile(ROOT/file, d/file)
            subprocess.run([lean, "-DwarningAsError=true", "-s", "65536",
                            "-o", file[:-5]+".olean", file],
                           cwd=d, env=env, check=True, timeout=120)
        (d/"Main.lean").write_text(PROGRAM)
        out = subprocess.check_output([lean, "--run", "Main.lean"], text=True,
                                      cwd=d, env=env, timeout=240).splitlines()
    dims = [(n, m) for n in range(1, 5) for m in range(1, 5) if n*m <= 4]
    rows = [line for n, m in dims for line in expected(n, m)]
    require(len(out) == len(rows), "wrong number of cases")
    for a, b in zip(out, rows, strict=True):
        require(a == b, f"disagreement at {b.split()[:3]}")
    cases = sum(5**(m*n) for n, m in dims)
    counts = sum(5*(m*n+1) for n, m in dims)
    print(f"PASS {len(dims)} shapes, {cases} boards, {5*cases} budget cases, "
          f"{counts} count tests")


if __name__ == "__main__":
    main()
