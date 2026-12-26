"""Freeze, produce, then independently audit the abstract star joins.

All outputs are exclusive. Production compiles local relations without
sampling, old colors, global witnesses or feedback from the later oracle.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.ternary_bag_join import join_bags

Q = [1, 3, 4]
SOURCES = ["scripts/ternary_bag_join.py", "scripts/verify_ternary_bags.py",
           "docs/TERNARY_BAGS_PROTOCOL-2026-12-23.md"]


def require(ok, error):
    """Mark failed checks even under optimized Python."""
    if not ok:
        raise ValueError(error)


def canonical(obj):
    """Canonical UTF-8 bytes used to bind generated inputs and receipts."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")


def digest(data):
    """Hash exact bytes, without absolute paths or host metadata."""
    return sha256(data).hexdigest()


def save(path, obj):
    """Exclusively create and confirm the stored object by reading it back."""
    payload = canonical(obj) + b"\n"
    with path.open("xb") as stream:
        stream.write(payload)
    require(path.read_bytes() == payload, "failed readback")
    return digest(payload)


def instance(n):
    """Two or three stars, with no unary pin on any of their vertices."""
    lists = [[1, 3], [3, 4], [1, 4]]
    domains = {"v": Q, "w": Q}
    bags, stars, exterior = [], [], [["v", "w"]]
    for i in range(n):
        u, x = f"u{i}", f"x{i}"
        domains[u] = lists[i]
        domains[x] = Q
        # Deliberately exercise variable order reversal on shared columns.
        bag = [u, "v", "w"] if i % 2 == 0 else ["w", "v", u]
        bags.append(bag)
        stars.append([x, [u, "v", "w"]])
        exterior.append([u, "v"])
    raw = exterior + [[x, a] for x, leaves in stars for a in leaves]
    return {"domains": domains, "edges": raw, "exterior": exterior, "stars": stars,
            "bags": bags, "tree": [[i-1, i] for i in range(1, n)]}


def plan():
    """Bind literal graph and decomposition data before any coloring work."""
    inputs = [instance(2), instance(3)]
    return {"sources": {f: digest((ROOT / f).read_bytes()) for f in SOURCES},
            "cases": inputs, "input_sha256": digest(canonical(inputs)),
            "seed": None, "seconds_per_stage": 60, "raw_word_limit": 5832}


def produce(case):
    """Project each star before imposing exterior edges, and join both variants."""
    domains = case["domains"]
    main = {x: d for x, d in domains.items() if not x.startswith("x")}
    true_tables, shadows = [], []
    for x, leaves in case["stars"]:
        table = [r for r in product(*(main[a] for a in leaves)) if set(domains[x])-set(r)]
        true_tables.append((leaves, table))
        for i, j in combinations(range(3), 2):
            shadows.append(([leaves[i], leaves[j]], sorted({(r[i], r[j]) for r in table})))
    neq = [(edge, [(a, b) for a, b in product(*(main[y] for y in edge)) if a != b])
           for edge in case["exterior"]]
    result = {"local": true_tables, "pair_projections": shadows}
    for name, tables in (("exact", true_tables), ("relaxation", shadows)):
        joined = join_bags(main, case["bags"], case["tree"], tables + neq)
        result[name] = joined
    # Reconstruct interior values solely from the matching exact bag rows.
    full = result["exact"]["witness"]
    if full is not None:
        full = dict(full)
        for x, leaves in case["stars"]:
            full[x] = min(set(domains[x]) - {full[a] for a in leaves})
    result["full_witness"] = full
    return result


def audit(case, result, cap):
    """Exhaust original vertex lists directly and check exact rows in both arms."""
    domains = case["domains"]
    names = sorted(domains)
    full, scanned = [], 0
    for word in product(*(domains[x] for x in names)):
        scanned += 1
        require(scanned <= cap, "word cap exceeded")
        d = dict(zip(names, word))
        if all(d[a] != d[b] for a, b in case["edges"]):
            full.append(d)
    local_pairs = []
    for i, (x, leaves) in enumerate(case["stars"]):
        # Here center colors are literal variables. No producer predicate
        # or message-passing helper participates in the independent check.
        words = set()
        for vals in product(*(domains[a] for a in [x]+leaves)):
            if all(vals[0] != v for v in vals[1:]):
                words.add(vals[1:])
        require(result["local"][i] == [leaves, [list(r) for r in sorted(words)]], "local rows")
        for a, b in combinations(range(3), 2):
            local_pairs.append([[leaves[a], leaves[b]],
                                [list(r) for r in sorted({(v[a], v[b]) for v in words})]])
    require(result["pair_projections"] == local_pairs, "pair rows")
    outside = [x for x in names if not x.startswith("x")]
    relaxed = []
    for word in product(*(domains[x] for x in outside)):
        d = dict(zip(outside, word))
        if all(d[a] != d[b] for a, b in case["exterior"]) and all(
                [d[a], d[b]] in table for (a, b), table in local_pairs):
            relaxed.append(d)
    require((result["full_witness"] in full) if full else result["full_witness"] is None,
            "invalid reconstructed witness")
    checks = {}
    for name, assignments in (("exact", full), ("relaxation", relaxed)):
        joined = result[name]
        expected = [[list(r) for r in sorted({tuple(d[a] for a in bag) for d in assignments})]
                    for bag in case["bags"]]
        require(joined["rows"] == expected, "bag row discrepancy")
        require(joined["status"] == ("sat" if assignments else "unsat"), "status discrepancy")
        candidates = [{x: d[x] for x in outside} for d in assignments]
        require((joined["witness"] in candidates) if assignments else joined["witness"] is None,
                "bad exterior witness")
        checks[name] = {"count": len(assignments), "surviving_rows": list(map(len, expected)),
                        "vw": sorted({(d["v"], d["w"]) for d in assignments}),
                        "w": sorted({d["w"] for d in assignments}),
                        "with_w_1": sum(d["w"] == 1 for d in assignments)}
    return {"scanned": scanned, "raw_solutions": full, "verified": checks}


def guard_checks():
    """Reject uncovered scopes and disconnected occurrences, check empty separators."""
    dom = {"a": Q, "b": Q, "c": Q}
    for bags, edges, tables in [
        ([["a"], ["b"], ["a", "c"]], [[0, 1], [1, 2]], []),
        ([["a", "b"], ["c"]], [[0, 1]], [(["a", "c"], [])]),
        ([["a"], ["b"], ["c"]], [[0, 1], [1, 0]], []),
    ]:
        try:
            join_bags(dom, bags, edges, tables)
        except ValueError:
            continue
        raise ValueError("accepted malformed decomposition")
    empty = join_bags(dom, [["a"], ["b", "c"]], [[0, 1]], [(["b"], [])])
    require(empty["rows"] == [[], []], "empty separator conflict")
    return {"rejected_invalid": 3, "empty_separator": "passed"}


def main():
    """Require a sealed producer and matching source hashes before any oracle call."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "produce", "check"])
    parser.add_argument("--stem", default="ternary-bags-2026-12-23")
    parser.add_argument("--output", type=Path, help="Fresh check-only report")
    args = parser.parse_args()
    require(Path(args.stem).name == args.stem and args.stem.isascii(), "invalid stem")
    require(args.output is None or args.stage == "check", "check-only output")
    start = monotonic()
    prefix = ROOT / "outputs"
    files = [prefix / (args.stem + "." + s + ".json") for s in ("plan", "producer", "check")]
    frozen = plan()
    if args.stage == "prepare":
        print(save(files[0], frozen))
        return 0
    raw = files[0].read_bytes()
    require(json.loads(raw) == frozen, "manifest changed")
    checking = args.stage == "check"
    out = (args.output or files[2]) if checking else files[1]
    require(not out.exists(), "choose a new report name")
    result = {"plan_sha256": digest(raw), "cases": [], "oracle_feedback": False}
    try:
        if checking:
            payload = files[1].read_bytes()
            result["producer_sha256"] = digest(payload)
            saved = json.loads(payload)
            require(saved["status"] == "sealed" and saved["plan_sha256"] == digest(raw)
                    and len(saved["cases"]) == 2, "incomplete production")
        else:
            result["guard_checks"] = guard_checks()
        for i, case in enumerate(frozen["cases"]):
            record = (audit(case, saved["cases"][i], frozen["raw_word_limit"])
                      if checking else produce(case))
            result["cases"].append(record)
            if monotonic()-start > frozen["seconds_per_stage"]:
                raise TimeoutError
        require(plan() == frozen, "changed inputs")
        result["status"] = "passed" if checking else "sealed"
    except (MemoryError, TimeoutError):
        result["status"] = "unknown"
    except ValueError as exc:
        result.update(status="disagreement", reason=str(exc))
    result["seconds"] = monotonic()-start
    print(result["status"], save(out, result))
    return int(result["status"] not in {"passed", "sealed"})


if __name__ == "__main__":
    raise SystemExit(main())
