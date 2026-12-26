"""Compare a two-ring parametrization with an independent raw-shore enumeration."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
from math import comb
from pathlib import Path
import gzip
import json
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "outputs"
STEM = OUT / "icosahedral-arity-2026-12-23"
RAW = OUT / "barrier-decisions-2026-12-23.inputs.json.gz"
TRIPLES = OUT / "icosahedral-census-2026-12-23.check.json"
COLORS = (1, 2, 3, 4)


def need(ok):
    """Enforce checks even when Python runs with optimization."""
    if not ok:
        raise ValueError("incomplete or inconsistent arity audit")


def read(name):
    """Decode the specified frozen receipt."""
    data = name.read_bytes()
    return json.loads(gzip.decompress(data) if name.suffix == ".gz" else data)


def save(file, obj):
    """Write deterministic bytes without overwriting any prior attempt."""
    raw = (json.dumps(obj, sort_keys=True, separators=(",", ":"))+"\n").encode()
    with file.open("xb") as f:
        f.write(gzip.compress(raw, mtime=0) if file.suffix == ".gz" else raw)


def ref(file):
    """Use repository-relative names only."""
    return {"path": file.resolve().relative_to(ROOT).as_posix(), "sha256": sha256(file.read_bytes()).hexdigest()}


def rings():
    """Outer ring U_i starts at the unique singleton. V_i touches U_i and U_{i+1}."""
    words = []
    for i in range(5):
        for a, b, c in permutations((1, 3, 4)):
            u = [a, b, c, b, c]
            for v, h in [([2, a, 2, a, b], c), ([c, a, 2, a, 2], b)]:
                # S7 is V4. S8, S9, S10 and S11 are V0 through V3.
                words.append("".join(map(str, [1, 2]+[u[(j-i)%5] for j in range(5)]
                             +[v[(j-i)%5] for j in (4, 0, 1, 2, 3)]+[h])))
    need(len(set(words)) == 60)
    return sorted(words)


def generate(words):
    """Intersect literal support masks, extending on the right in increasing site order."""
    masks = {(x, a): sum(1 << j for j, w in enumerate(words) if int(w[x]) == a)
             for x in range(2, 13) for a in COLORS}
    good, bad = Counter(), []

    def extend(prefix, support, first):
        """The prefix of a minimal obstruction is feasible, so no obstruction is skipped."""
        good[len(prefix)] += 1
        for x in range(first, 13):
            for a in COLORS:
                t = prefix+((x, a),)
                keep = support & masks[x, a]
                if keep:
                    extend(t, keep, x+1)
                    continue
                witnesses = []
                for k in range(len(t)):
                    subset = (1 << len(words))-1
                    for y in t[:k]+t[k+1:]:
                        subset &= masks[y]
                    if not subset:
                        break
                    witnesses.append((subset & -subset).bit_length()-1)
                else:
                    bad.append([t, witnesses])

    extend((), (1 << len(words))-1, 2)
    return {"words": words, "feasible": [good[k] for k in range(12)], "minimal": bad}


def direct(raw):
    """Use only raw line shores and anchors. No ring formula or masks."""
    sides = ["S"+str(i) for i in range(13)]
    need(raw["sides"] == sides and raw["anchors"] == {"S0": 1, "S1": 2} and not raw["states"])
    edges = []
    for line in raw["lines"]:
        a, b = sorted([sides.index(line["left"]), sides.index(line["right"])])
        need(line["kind"] == ("bridge" if a == b else "separator"))
        if a < b:
            edges.append((a, b))
    rows = ["12"]
    for x in range(2, 13):
        rows = [w+a for w in rows for a in "1234"
                if all(w[i] != a for i, j in edges if j == x)]
    need(all(all(w[i] != w[j] for i, j in edges) for w in rows))
    return rows


def verify(raw, rec):
    """Generate all subwords and add a new smallest face to check negative borders."""
    words = direct(raw)
    need(words == rec["words"])
    good = set()
    for w in words:
        parts = [()]
        for x in range(2, 13):
            parts += [t+((x, int(w[x])),) for t in parts]
        good.update(parts)
    possible = Counter(map(len, good))
    need(rec["feasible"] == [possible[k] for k in range(12)])
    bad = set()
    for t in good:
        for x in range(2, t[0][0] if t else 13):
            for color in range(1, 5):
                q = ((x, color),)+t
                if q not in good and all(q[:i]+q[i+1:] in good for i in range(1, len(q))):
                    bad.add(q)
    need(len(bad) == len(rec["minimal"]))
    scopes, reps = defaultdict(set), {}
    for pairs, ids in rec["minimal"]:
        t = tuple(map(tuple, pairs))
        need(t in bad and len(ids) == len(t))
        bad.remove(t)
        for i, j in enumerate(ids):
            need(0 <= j < len(words) and all((int(words[j][x]) == a) == (i != k)
                                              for k, (x, a) in enumerate(t)))
        scopes[len(t)].add(tuple(x for x, a in t))
        reps.setdefault(str(len(t)), {"literals": pairs, "deletion_witnesses": [words[j] for j in ids]})
    need(not bad)
    counts = Counter(len(t) for t, ids in rec["minimal"])
    need(counts[3] == 495 and len(scopes[3]) == 55)
    return {"total_states": 5**11, "supported": len(good), "unsupported": 5**11-len(good),
            "max_arity": max(counts), "representatives": reps,
            "by_size": [{"size": i, "total": comb(11, i)*4**i, "feasible": possible[i],
                         "minimal": counts[i], "scopes": len(scopes[i])} for i in range(12)]}


def main():
    """Seal a complete producer before beginning raw validation."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--stem", type=Path, default=STEM)
    args = ap.parse_args()
    start = monotonic()
    files = [args.stem.with_suffix(s) for s in (".plan.json", ".production.json.gz", ".index.json", ".check.json")]
    plan, producer, index, final = files
    save(plan, {"sources": [ref(f) for f in (Path(__file__), RAW, TRIPLES,
                ROOT/"docs/ICOSAHEDRAL_ARITY_PROTOCOL-2026-12-23.md")], "seed": None,
                "strokes": 30, "sides": 13, "seconds_per_stage": 300})
    save(producer, generate(rings()))
    need(monotonic()-start < 300)
    save(index, {"plan": ref(plan), "producer": ref(producer), "seconds": monotonic()-start})
    begin = monotonic()
    need(read(index)["producer"] == ref(producer) and read(index)["plan"] == ref(plan))
    case = read(RAW)["cases"][30]
    need(case["family"] == "barrier" and case["strokes"] == 30)
    answer = verify(case["adapted"]["contact_document"], read(producer))
    need(monotonic()-begin < 300)
    save(final, dict(status="passed", index=ref(index), check_seconds=monotonic()-begin, **answer))
    print(answer)


if __name__ == "__main__":
    main()
