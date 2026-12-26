"""Independently compare all saved 12-site matrices to raw literal projections."""

from argparse import ArgumentParser
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.run_octahedron_gaps import (
    PLAN, OUTPUT, PINS, freeze, read_report, reference, require, same, write_new,
)
from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts
from scripts.validate_quaternary_contacts_v2 import audit_document
from scripts import verify_octahedron_pins as reduced


def enumerate_raw(doc, labels):
    """Enumerate core and free leaf words on raw separators, ignoring all matrices."""
    fixed = doc["anchors"]
    edges = {(e["left"], e["right"]) for e in doc["lines"] if e["kind"] == "separator"}
    core = [labels[x] for x in "habcd"]
    leaves = [v for v in doc["sides"] if v not in fixed and v not in core]
    require(len(leaves) <= 4, "free leaf budget")
    solutions = []
    for word in product(range(1, 5), repeat=5):
        values = {**fixed, **dict(zip(core, word))}
        if any(a in values and b in values and values[a] == values[b] for a, b in edges):
            continue
        for rest in product(range(1, 5), repeat=len(leaves)):
            full = {**values, **dict(zip(leaves, rest))}
            if all(full[a] != full[b] for a, b in edges):
                solutions.append(tuple(full[v] for v in doc["sides"]))
    require(bool(solutions), "expected at least one solution")
    return solutions


def compare(doc, labels, solutions, outcome):
    """Compare unary domains and both matrix directions against complete words."""
    names = {v: k for k, v in labels.items()}
    ids = [names[v] for v in doc["sides"]]
    matrix = outcome["relations"]
    gaps = []
    for i, name in enumerate(ids):
        true = sorted({word[i] for word in solutions})
        same(outcome["domains"][i], true, "unary mismatch at " + name)
        same(matrix[i][i], sum(1 << (5*(a-1)) for a in true), "diagonal mismatch")
    for i, j in combinations(range(12), 2):
        forward = {(a, b) for a, b in product(range(1, 5), repeat=2)
                   if matrix[i][j] & (1 << (4*(a-1)+b-1))}
        reverse = {(b, a) for a, b in product(range(1, 5), repeat=2)
                   if matrix[j][i] & (1 << (4*(a-1)+b-1))}
        actual = {(w[i], w[j]) for w in solutions}
        require(actual <= forward == reverse, "lost pair or wrong transpose")
        if forward != actual:
            gaps.append({"sites": [ids[i], ids[j]], "unsupported": sorted(forward-actual)})
    return {"exact_unary": True, "exact_binary": not gaps, "gaps": gaps,
            "unsupported_count": sum(len(row["unsupported"]) for row in gaps)}


def audit_case(case, saved, labels, seen):
    """Replay both frozen producers and check the selected five-site gap identity."""
    doc = case["document"]
    require(saved["id"] == case["id"], "record order")
    plain, structural = saved["plain"], saved["structural"]
    require(audit_document(doc, plain)["metadata_passed"], "plain replay")
    checked = audit_saturation_contacts(doc, structural)
    require(checked["passed"], "structural replay")
    solutions = enumerate_raw(doc, labels)
    full_index = [doc["sides"].index(labels[x]) for x in reduced.SITES]
    words = sorted({tuple(w[i] for i in full_index) for w in solutions})
    lists, counts = [], []
    for x in reduced.SITES:
        literal = (doc["anchors"].get(labels[x], 0), doc["anchors"].get(labels["p_"+x], 0))
        group = reduced.local_classes(x)
        choices, = (k for k in group if literal in group[k])
        require(literal == min(group[choices]), "noncanonical representative")
        lists.append(choices)
        counts.append(len(group[choices]))
    require(tuple(lists) not in seen, "duplicate list class")
    seen.add(tuple(lists))
    matrix, _ = reduced.close(lists)
    gaps = reduced.compare(matrix, words)
    require(gaps, "chosen pattern is not an excess class")
    same([[plain["relations"][i][j] for j in full_index] for i in full_index], matrix,
         "full and reduced PC differ on the core")
    return {"id": case["id"], "pins": doc["anchors"], "lists": lists, "weight": prod(counts),
            "solutions": len(solutions), "witness": dict(zip(doc["sides"], solutions[0])),
            "core_solutions": words, "reduced_gaps": gaps, "structural_replay": True,
            "plain_replay": True, "conditional_equalities": structural["conditional_eq"]["equal_names"],
            "plain": compare(doc, labels, solutions, plain),
            "structural": compare(doc, labels, solutions, structural)}


def main():
    """Require the complete producer archive before launching any color check."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), "choose a fresh report path")
    start = monotonic()
    plan, archive = read_report(PLAN), read_report(OUTPUT)
    same(freeze(), plan, "source or input drift")
    same(archive["plan"], reference(PLAN), "wrong archive")
    require(len(archive["rows"]) == len(plan["cases"]) == 19, "producer barrier")
    rows, seen = [], set()
    report = {"archive": reference(OUTPUT), "checker": reference(Path(__file__)),
              "rows": rows, "mapping": plan["mapping"], "oracle_feedback": False}
    try:
        for case, saved in zip(plan["cases"], archive["rows"]):
            rows.append(audit_case(case, saved, plan["mapping"], seen))
            if monotonic()-start > plan["soft_seconds"]:
                raise TimeoutError("offline deadline")
        weight = sum(r["weight"] for r in rows)
        old = read_report(PINS)
        require(len(seen) == old["list_classes"]["sat_with_unsupported_pair"] == 19
                and weight == old["pins_by_result"]["sat_with_unsupported_pair"] == 136,
                "incomplete gap coverage")
        report.update(unique_classes=len(seen), represented_reduced_pins=weight,
                      representative_count=len(rows), full_solution_count=sum(r["solutions"] for r in rows))
        for kind in ("plain", "structural"):
            report[kind] = {"exact_binary_cases": sum(r[kind]["exact_binary"] for r in rows),
                            "unsupported_pairs": sum(r[kind]["unsupported_count"] for r in rows)}
        report["status"] = "passed" if report["structural"]["exact_binary_cases"] == 19 else "residual_gap"
    except (AssertionError, ValueError, MemoryError, TimeoutError) as error:
        report.update(status="unknown" if isinstance(error, (TimeoutError, MemoryError)) else "disagreement",
                      case=len(rows), reason=type(error).__name__)
        print(str(error))
    report["seconds"] = monotonic()-start
    write_new(args.output, report)
    print(report["status"], report.get("plain"), report.get("structural"), reference(args.output))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
