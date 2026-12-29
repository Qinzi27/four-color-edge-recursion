"""Match the generated Lean patterns to the externally enumerated candidates.

Usage: pass the directory retained by formal/shapes/search/check_palette.py
with --keep. This uses the same C++ generators but recombines the halves
independently. It makes no call to a SAT solver. Coverage of *all* possible
exceptional shapes is still an external computation.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT/"formal/shapes/search"
sys.path.insert(0, str(SRC))
import check_e2 as original

require = original.require
digest = original.digest


def entries(folder):
    """Decode the generated Lean blocks with integer quotient and remainder."""
    idx, keys, files = 0, {}, {}
    for path in sorted(folder.glob("Palette[0-9][0-9][0-9][0-9].lean")):
        text = path.read_text()
        claims = re.findall(r"^theorem case(\d+) \(v : Strip.PaletteView.View (\d+) (\d+) (\d+) (\d+)\)", text, re.M)
        cells = re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", text)
        require(cells and [q[1:] for q in claims] == cells, ("table", path.name))
        files[path.name] = sha256(text.encode()).hexdigest()
        for number, width, height, mask, absent in claims:
            require(idx == int(number), "wrong case index")
            width, height, absent, mask = map(int, (width, height, absent, mask))
            words = []
            for k in range(1, height+1):
                word = (mask // (2**(20*k+1))) % (2**width)
                mask -= word*2**(20*k+1)
                words.append(word)
            key = (width, tuple(words), absent)
            require(not mask and key not in keys, "padding or duplicate entry")
            keys[key] = idx
            idx += 1
    require(idx == 2079, "missing entries")
    return keys, digest(files)


def opposite(row, width):
    """Reflection reading the opposite side inwards."""
    return sum((row // 2**i % 2)*2**(width-1-i) for i in range(width))


def rejoin(left, right, same):
    """Reconstruct the eighteen columns using ten left and eight right bits.

    Compare both common columns individually. At equal budgets keep
    only one order. No call to the reference seam packing or join.
    """
    index = {}
    for y in right:
        signature = tuple(((r//512)%2, (r//256)%2) for r in y)
        index.setdefault(signature, []).append(y)
    pairs = set()
    for x in left:
        signature = tuple(((r//256)%2, (r//512)%2) for r in x)
        for y in index.get(signature, []):
            if same and y > x:
                continue
            mask = tuple(l+1024*opposite(r, 8) for l, r in zip(x, y))
            require(tuple(opposite(a, 18)%1024 for a in mask) == y, "reflection")
            pairs.add(mask)
    return pairs


def calculate(work, keys):
    """Recompute all projected sets before testing membership of prefixes."""
    engine = work/"geometry"
    subprocess.run([shutil.which("c++"), *original.PLAN["compiler_options"],
                    SRC/"enumerate.cpp", "-o", engine], timeout=60, check=True)
    reference = json.loads((ROOT/"outputs/odd-e2-shapes-2026-12-29-r1.json").read_bytes())
    deadline = monotonic()+600
    touched, failed, counts, first = set(), set(), {}, []

    def reject(label, boxes, width):
        keep, matches = set(), []
        for m in sorted(boxes):
            reasons = [next((keys[width, m[:h], d] for h in range(1, 12)
                             if (width, m[:h], d) in keys), None) for d in (0, 3)]
            if None in reasons:
                keep.add(m)
            else:
                touched.update(reasons)
                failed.add((width, m))
                matches.append((m, *reasons))
        require(original.describe(keep) == reference["halves" if width == 10 else "pairs"][label]["palette"],
                ("survivors", label))
        counts[label] = dict(total=len(boxes), excluded=len(matches), kept=len(keep),
                             double_witness_sha256=digest(matches))
        if matches:
            first.append((label, *matches[0]))
        return keep

    def half(label, allowed=None):
        words = None
        if allowed is not None:
            words = {sum((opposite(a//256, 2))*4**(10-i) for i, a in enumerate(rows))
                     for rows in allowed}
        boxes = original.enumerate_boxes(engine, label[0], int(label[1]), deadline, words=words)
        have = original.describe(boxes)
        expect = reference["halves"][label]
        require(all(have[k] == expect[k] for k in have), ("projected set", label))
        return boxes

    def join(label, left, right):
        boxes = rejoin(left, right, left is right)
        require(original.describe(boxes) == reference["pairs"][label]["input"], ("pairs", label))
        if label == "A67":
            return
        keep = reject(label, boxes, 18)
        if label[0] == "B":
            require(not keep, label)
        else:
            exc = {m for m in keep if original.rectangle(m)}
            require(original.describe(keep-exc) == reference["pairs"][label]["kept"], label)
            for m in keep-exc:
                centres = set(range(1, 18, 3))
                occupied = lambda r, c: r // 2**c % 2
                require(all(occupied(m[5], j) for j in centres), "missing centre")
                hit = {j for j in centres for r in m if occupied(r, j) and
                       any(occupied(r, j+d) for d in (-1, 1))}
                require(len(hit) <= 2, "excess touches")

    a6, a7 = half("A6"), half("A7")
    join("A67", a6, a7)
    join("A77", a7, a7)
    join("A68", a6, half("A8", a6))
    require(not reject("B6", half("B6"), 10), "unresolved ten-unit pairing")
    b7 = reject("B7", half("B7"), 10)
    join("B79", b7, half("B9", b7))
    b8 = half("B8")
    join("B88", b8, b8)
    return dict(cases=counts, examples=first, unique_rejected_windows=len(failed),
                used_entries=len(touched), total_with_repetitions=sum(x["total"] for x in counts.values()),
                rejected_with_repetitions=sum(x["excluded"] for x in counts.values()))


def main():
    """Write to an exclusive output or compare with a previous audit."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path)
    group.add_argument("--check", type=Path)
    args = parser.parse_args()
    keys, source_hash = entries(args.build)
    with TemporaryDirectory() as work:
        r = calculate(Path(work), keys)
    require((r["total_with_repetitions"], r["rejected_with_repetitions"],
             r["unique_rejected_windows"], r["used_entries"]) ==
            (3934, 3859, 3711, 2065), "unexpected coverage counts")
    r.update(generated_sha256=source_hash, table_entries=len(keys),
             entry_counts=sorted(Counter((w, len(q), d) for w, q, d in keys).items()),
             sources={p.name: sha256(p.read_bytes()).hexdigest() for p in
                      [Path(__file__), SRC/"check_e2.py", SRC/"enumerate.cpp"]},
             scope="External geometry enumeration, separate seam and forbidden-prefix audit")
    data = json.dumps(r, sort_keys=True, indent=2)+"\n"
    if args.output:
        with args.output.open("x") as stream:
            stream.write(data)
    if args.check:
        require(args.check.read_bytes() == data.encode(), "frozen result mismatch")
    print(r["used_entries"], r["unique_rejected_windows"], r["total_with_repetitions"],
          r["rejected_with_repetitions"])


if __name__ == "__main__":
    main()
