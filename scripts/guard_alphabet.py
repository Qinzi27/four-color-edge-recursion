"""Fixed-length row coding and a sharp four-color lower-bound family.

For a single feasible separator row and m ordered target faces, encode
their nonempty support sets as m digits of radix 15. This is a model of
the optional support payload; the working solver retains fast bit sets.
The independent checker enumerates each five-face branch, not global
assignments of the product. No extra choices are submitted by this test.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.run_joint_guard import OUT, DATE, digest, path, read_report, reference, require, write_new


def encode(masks):
    """Encode m nonzero four-color masks into exactly bit_length(15**m-1) bits."""
    number = 0
    for mask in masks:
        require(type(mask) is int and 1 <= mask <= 15, "nonempty four-color support")
        number = 15*number + mask-1
    return number, (15**len(masks)-1).bit_length()


def decode(value, m):
    """Recover a fixed ordered list of nonzero masks, including leading 1 digits."""
    require(type(m) is int and m >= 0 and type(value) is int and 0 <= value < 15**m, "code range")
    row = []
    for _ in range(m):
        value, digit = divmod(value, 15)
        row.append(digit+1)
    return row[::-1]


def instance(m):
    """Use a fixed tree for every message of a given length. z is the receiver site."""
    edges = [("p", "r"), ("r", "z"), ("z", "s")]+[("s", "f"+str(c)) for c in (1, 2, 3)]
    for i in range(m):
        for k in range(1, 16):
            lab = f"{i}_{k}"
            y, x = "y"+lab, "x"+lab
            edges.extend([("s", y), (y, x)]+[(x, x+"_"+str(a)) for a in range(3)])
    return {"sides": sorted({v for e in edges for v in e}), "anchors": {"p": 1, "r": 2},
            "lines": [dict(id="L"+str(j), kind="separator", left=a, right=b)
                      for j, (a, b) in enumerate(edges)]}


def assignments(word):
    """Swap the named branch with a dummy. The multiset of lists never changes."""
    pins = {"f1": 1, "f2": 2, "f3": 3}
    for i, letter in enumerate(word):
        for j in range(1, 16):
            mask = letter if j == 1 else 1 if j == letter else j
            forbidden = [c for c in range(1, 5) if not mask & (1 << (c-1))]
            for k, c in enumerate(forbidden):
                pins[f"x{i}_{j}_{k}"] = c
    return pins


def freeze():
    """Bind all 240 graph questions and the larger standalone code census."""
    sources = [Path(__file__), ROOT/"scripts/joint_guard.py", ROOT/"scripts/guard_decomposition.py",
               ROOT/"scripts/automatic_blocks.py", ROOT/"scripts/ternary_elimination.py",
               ROOT/"docs"/("GUARD_ALPHABET_PROTOCOL"+DATE+".md")]
    return {"sources": [reference(f) for f in sources], "seed": None, "seconds": 300,
            "graphs": [dict(raw=instance(m), m=m, cases=[dict(word=list(w), pins=assignments(w))
                      for w in product(range(1, 16), repeat=m)]) for m in (1, 2)], "max_digits": 4}


def measure(plan, start):
    """Use only the public conditioned inference interface. Save actual observed masks."""
    from scripts.joint_guard import JointGuard
    answer = []
    for item in plan["graphs"]:
        raw = item["raw"]
        engine = JointGuard(raw)
        z = raw["sides"].index("z")
        targets = [raw["sides"].index(f"x{i}_1") for i in range(item["m"])]
        for q in item["cases"]:
            require(monotonic()-start < plan["seconds"], "incomplete")
            state = engine.condition(q["pins"])
            pairs = [state["relations"][z][x] for x in targets]
            answer.append(dict(inputs=digest(q), count=state["count"], pairs=pairs,
                               code=list(encode([pair & 15 for pair in pairs]))))
    return answer


def check(plan, rows, start):
    """Independent five-face enumeration of each branch type and its weight."""
    weights = {}
    for mask in range(1, 16):
        banned = [j+1 for j in range(4) if not (mask >> j) % 2]
        values = [w for w in product(range(1, 5), repeat=5)
                  if w[0] != 4 and w[0] != w[1] and all(a != w[1] for a in w[2:])
                  and list(w[2:2+len(banned)]) == banned]
        require(sum(2**(x-1) for x in {w[1] for w in values}) == mask, "branch list")
        k = mask.bit_count()
        require(len(values) == 3**(k-1)*(2*k+int(bool(mask & 8))), "branch weight")
        weights[mask] = len(values)
    unit = 1
    for n in weights.values():
        unit *= n
    words = {}
    for m in range(plan["max_digits"]+1):
        for rank, word in enumerate(product(range(1, 16), repeat=m)):
            require(encode(word) == (rank, (15**m-1).bit_length()) and decode(rank, m) == list(word),
                    "code round trip")
        words[str(m)] = 15**m
    pos, summary = 0, []
    for item in plan["graphs"]:
        m = item["m"]
        for q in item["cases"]:
            got = rows[pos]
            pos += 1
            require(got["inputs"] == digest(q) and got["count"] == 2*unit**m, "constant mass")
            require(got["pairs"] == [mask+(mask << 8) for mask in q["word"]], "cross supports")
            require(decode(got["code"][0], m) == q["word"], "disclosed row")
        summary.append(dict(targets=m, nodes=len(item["raw"]["sides"]), count=2*unit**m,
                            payloads=15**m, bits=(15**m-1).bit_length()))
    require(pos == len(rows) and monotonic()-start < plan["seconds"], "incomplete check")
    return dict(unit=unit, weights={str(x): y for x, y in weights.items()}, codes=words, graphs=summary)


def main():
    """Separate plan, producer and verification files, always exclusively created."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("plan", "produce", "check"))
    ap.add_argument("--stem", type=Path, default=OUT/("guard-alphabet"+DATE))
    args = ap.parse_args()
    start = monotonic()
    plan = freeze()
    p, f, idx, result = [path(args.stem, k) for k in
                         ("plan.json.gz", "production.json.gz", "index.json", "check.json")]
    if args.stage == "plan":
        write_new(p, plan)
        return
    require(plan == read_report(p), "source drift")
    if args.stage == "produce":
        write_new(f, measure(plan, start))
        write_new(idx, dict(plan=reference(p), producer=reference(f), seconds=monotonic()-start))
        return
    seal = read_report(idx)
    require(seal["plan"] == reference(p) and seal["producer"] == reference(f), "seal")
    answer = check(plan, read_report(f), start)
    write_new(result, dict(index=reference(idx), status="passed", seconds=monotonic()-start, **answer))
    print(answer)


if __name__ == "__main__":
    main()
