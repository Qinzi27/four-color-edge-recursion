"""Static raw-vs-structural PC controls on bipyramids with two private leaves.

The producer and offline audit are distinct invocations. The exact projection
enumerator uses raw edge inequalities and literal anchors only. No coloring
policy, geometric realization or commitment trajectory is tested.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from fourcolor.relation_names import relation_closure
from scripts.audit_quaternary_triangle_saturation import audit_triangle_saturation
from scripts.quaternary_nogood_closure import audit_matrix_closure
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_quaternary_scoped_nogoods import (
    checksum, digest, read_report, reference, require, same, write_new,
)

DEFAULT = ROOT / "outputs/bipyramid-controls-2026-12-23"
PROTOCOL = ROOT / "docs/BIPYRAMID_CONTROLS_PROTOCOL-2026-12-23.md"
PARENT = ROOT / "outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz"
PARENT_SHA = "1851aeed6227dd35462e61b6dd354dff902def39e1c47526c546cdfb8c2d509d"
K = (1, 2, 3, 4)


def raw_case(n, pin):
    """Keep both leaf vertices in all three conditions, even when p_h is free."""
    rim = [f"v{i}" for i in range(n)]
    edges = list(zip(rim, rim[1:] + rim[:1])) + list(product(("r", "h"), rim))
    edges.extend([("r", "p_r"), ("h", "p_h")])
    raw = {"sides": ["r", "h", *rim, "p_r", "p_h"], "anchors": {"r": 2, "p_r": 1},
           "lines": [{"id": f"L{i}", "kind": "separator", "left": x, "right": y}
                     for i, (x, y) in enumerate(edges)]}
    if pin is not None:
        raw["anchors"]["p_h"] = pin
    return {"n": n, "p_h": pin, "raw": raw, "sha256": digest(raw)}


def plan():
    """Bind the entire October list plus the local protocol and loaded modules."""
    require(checksum(PARENT) == PARENT_SHA, "October parent digest mismatch")
    sources = read_report(PARENT)["source_sha256"]
    require(len(sources) == 357, "ancestor coverage")
    for name, expected in sources.items():
        require(checksum(ROOT / name) == expected, "source drift: " + name)
    paths = {PROTOCOL, PARENT, Path(__file__).resolve()}
    for module in tuple(sys.modules.values()):
        source = getattr(module, "__file__", None)
        if source and source.endswith(".py") and Path(source).resolve().is_relative_to(ROOT):
            paths.add(Path(source).resolve())
    sources.update({path.relative_to(ROOT).as_posix(): checksum(path) for path in paths})
    return {"version": "bipyramid-static-v1", "sources": sources, "seed": None,
            "decision_limit": 0, "probe_limit": 0, "soft_seconds": 300,
            "assignment_limit": 4**10, "node_limit": 1_000_000,
            "cases": [raw_case(n, pin) for n in range(3, 9) for pin in (None, 1, 2)]}


def initial(raw):
    """Encode only diagonal identities, raw anchors, and actual separators."""
    sides = raw["sides"]
    adjacent = {frozenset((line["left"], line["right"])) for line in raw["lines"]}
    domains = {v: (raw["anchors"][v],) if v in raw["anchors"] else K for v in sides}
    return [[sum(1 << (4*(a-1)+b-1) for a in domains[x] for b in domains[y]
                 if (a == b if x == y else a != b or frozenset((x, y)) not in adjacent))
             for y in sides] for x in sides]


def produce(case):
    """Return both complete producer objects without querying any raw oracle."""
    raw = case["raw"]
    matrix = initial(raw)
    plain = relation_closure(matrix)
    enhanced = solve_triangle_saturation(raw, decision_limit=0, probe_limit=0)
    same(digest(raw), case["sha256"], "raw mutation")
    return {"input_sha256": case["sha256"], "initial": matrix,
            "plain": plain, "structural": enhanced}


def project(raw, n):
    """Scan every rim word once, then all free apex/leaf names on raw edges.

    Reconstruct expected adjacency by testing index differences and vertex
    types rather than calling the raw-case constructor or either propagator.
    """
    sides, anchors = raw["sides"], raw["anchors"]
    rows = raw["lines"]
    edges = {tuple(sorted((sides.index(row["left"]), sides.index(row["right"])))) for row in rows}
    rim = range(2, n+2)
    expected = {(i, j) for i, j in combinations(rim, 2) if j-i in (1, n-1)}
    expected.update((i, j) for i in (0, 1) for j in rim)
    expected.update({(0, n+2), (1, n+3)})
    require(len(rows) == len(edges) == 3*n+2 and expected == edges, "literal graph mismatch")
    fixed = {sides.index(v): c for v, c in anchors.items()}
    require(fixed[0] == 2 and fixed[n+2] == 1, "missing frame pins")
    leaf = (fixed[n+3],) if n+3 in fixed else K
    length = len(sides)
    support = [[0]*length for _ in sides]
    count = scanned = rim_words = 0
    witness = None
    stream = sha256()
    for word in product(K, repeat=n):
        rim_words += 1
        for h, p in product(K, leaf):
            values = (2, h, *word, 1, p)
            scanned += 1
            if any(values[i] == values[j] for i, j in edges):
                continue
            count += 1
            stream.update(bytes(values))
            if witness is None:
                witness = dict(zip(sides, values))
            for i, a in enumerate(values):
                for j, b in enumerate(values):
                    support[i][j] |= 1 << (4*(a-1)+b-1)
    require(rim_words == 4**n and scanned == 4**(length-len(fixed)), "word coverage")
    return {"solutions": count, "rim_words": rim_words, "raw_assignments": scanned,
            "witness": witness, "solution_bytes_sha256": stream.hexdigest(), "support": support}


def differences(sides, actual, exact, conflict):
    """Count each pair once and distinguish a stopped matrix from its verdict."""
    counts = {"lost_unary": 0, "lost_binary": 0, "extra_unary": 0, "extra_binary": 0}
    first = {}
    for i, x in enumerate(sides):
        for j in range(i, len(sides)):
            kind = "unary" if i == j else "binary"
            for a, b in product(K, repeat=2):
                bit = 1 << (4*(a-1)+b-1)
                other = 1 << (4*(b-1)+a-1)
                retained = bool(actual[i][j] & bit)
                require(retained == bool(actual[j][i] & other), "asymmetric producer matrix")
                true = bool(exact[i][j] & bit)
                if retained != true:
                    key = ("lost_" if true else "extra_") + kind
                    counts[key] += 1
                    first.setdefault(key, [[x, a]] if i == j else [[x, a], [sides[j], b]])
    # A sound conflict stops upon the first empty relation. Its remaining
    # internal records are diagnostic, not candidates offered for assignment.
    raw_counts = dict(counts)
    if conflict:
        require(not any(mask for row in exact for mask in row), "false conflict")
        counts["extra_unary"] = counts["extra_binary"] = 0
    return {"conflict": conflict, **counts, "exact_projection": not any(counts.values()),
            "literal_counts_including_stopped_matrix": raw_counts, "first_literal_differences": first}


def evaluate(case, item, frozen):
    """Audit both traces, compare two exhaustive checks and verified DFS."""
    n, pin, raw = case["n"], case["p_h"], case["raw"]
    same(item["input_sha256"], case["sha256"], "order drift")
    same(item["initial"], initial(raw), "initial relation drift")
    pc = audit_matrix_closure(item["initial"], item["plain"])
    env = item["structural"]
    run = env["run"]
    require(run["decision_limit"] == run["probe_limit"] == 0 and not run["events"]
            and len(run["phases"]) == 1, "nonstatic production")
    structural = audit_triangle_saturation(raw, env, assignment_limit=frozen["assignment_limit"],
                                           node_limit=frozen["node_limit"])
    require(pc["passed"] and structural["passed"], "certificate failure")
    if structural["oracle_unknown"]:
        raise TimeoutError("unknown raw DFS")
    exact = project(raw, n)
    enumeration = structural["full_enumeration"]
    require(enumeration["literal_assignments_checked"] == exact["raw_assignments"]
            and enumeration["initial_legal_assignments"] == exact["solutions"], "audit census drift")
    outcome = run["phases"][0]["outcome"]
    plain = differences(raw["sides"], item["plain"]["relations"], exact["support"],
                        item["plain"]["conflict"])
    enhanced = differences(raw["sides"], outcome["relations"], exact["support"],
                           outcome["status"] == "conflict")
    t, d = 2**n + 2*(-1)**n, 1 + (-1)**n
    predicted = {None: 3*(t+3*d), 1: t+2*d, 2: 3*d}[pin]
    m = n//2
    expected_gap = 6*m*(m-1) + 3*(m*m-2*m) if not n%2 and pin == 2 else None
    sat = exact["solutions"] > 0
    for summary in (plain, enhanced):
        summary["missed_unsat"] = not sat and not summary["conflict"]
    predictions = (predicted == exact["solutions"] and enhanced["exact_projection"]
                   and enhanced["conflict"] == (not sat) and not plain["conflict"]
                   and plain["exact_projection"] == (n%2 == 0 and pin != 2)
                   and (expected_gap is None or plain["extra_binary"] == expected_gap))
    return {"n": n, "p_h": pin, "sha256": case["sha256"], "exact": exact,
            "expected_solutions": predicted, "predictions_match": predictions,
            "expected_even_pinned_gap": expected_gap, "plain": plain, "structural": enhanced,
            "structural_equalities": outcome["equal_names"], "plain_audit": pc,
            "structural_audit": structural, "dfs": structural["oracle_records"][0]["result"]["status"]}


def main():
    """Seal all producer bytes before allowing the independent verification stage."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--prefix", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output and args.stage != "check":
        parser.error("--output is only for rechecking sealed evidence")
    start = monotonic()
    stem = str(args.prefix.resolve())
    manifest, batch, seal = [Path(stem+s) for s in (".plan.json", ".producer.json.gz", ".index.json")]
    frozen = plan()
    if args.stage == "prepare":
        write_new(manifest, frozen)
        print(reference(manifest))
        return 0
    same(read_report(manifest), frozen, "frozen plan drift")
    checking = args.stage == "check"
    out = (args.output or Path(stem+".check.json")) if checking else batch
    require(not out.exists(), "choose a fresh output")
    report = {"plan": reference(manifest), "rows": [], "status": "incomplete",
              "oracle_feedback": False, "stage": args.stage}
    if checking:
        same(read_report(seal), {"plan": reference(manifest), "batch": reference(batch)}, "seal drift")
        saved = read_report(batch)
        require(saved["status"] == "sealed" and len(saved["rows"]) == 18, "incomplete batch")
        same(saved["plan"], reference(manifest), "unbound producer")
        report["index"] = reference(seal)
    try:
        for i, case in enumerate(frozen["cases"]):
            row = evaluate(case, saved["rows"][i], frozen) if checking else produce(case)
            report["rows"].append(row)
            if monotonic()-start > frozen["soft_seconds"]:
                raise TimeoutError("stage budget")
        same(plan(), frozen, "source drift during run")
        if checking:
            rows = report["rows"]
            report.update(status="passed", meaning="evidence and solution preservation only",
                          predictions_match=all(row["predictions_match"] for row in rows))
            for mode in ("plain", "structural"):
                report[mode] = {field: sum(r[mode][field] for r in rows)
                                for field in ("exact_projection", "missed_unsat", "conflict",
                                              "extra_unary", "extra_binary", "lost_unary", "lost_binary")}
                if report[mode]["lost_unary"] or report[mode]["lost_binary"]:
                    report["status"] = "lost_support"
        else:
            report["status"] = "sealed"
    except (TimeoutError, MemoryError) as error:
        report.update(status="unknown", reason=type(error).__name__)
    except (AssertionError, ValueError) as error:
        report.update(status="error", reason=type(error).__name__)
        print("audit disagreement", error)
    report["seconds"] = monotonic()-start
    write_new(out, report)
    same(read_report(out), report, "record readback")
    if not checking and report["status"] == "sealed":
        write_new(seal, {"plan": reference(manifest), "batch": reference(batch)})
    print(report["status"], len(report["rows"]), reference(out))
    if checking:
        print(report.get("plain"), report.get("structural"), report.get("predictions_match"))
    return int(report["status"] not in ("sealed", "passed"))


if __name__ == "__main__":
    raise SystemExit(main())
