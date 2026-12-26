"""Freeze decisions on all dodecahedral prefixes, then audit their exact supports."""

from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.coverage_barrier import (
    STEM as PRIOR, plan as prior_plan, adapt_exported_geometry, audit_geometry, digest,
    path, read_report, reference, require, same, write_new,
)

DEFAULT = ROOT / "outputs/barrier-decisions-2026-12-23"
K = (1, 2, 3, 4)


def manifest():
    """Use the sealed input geometry only. No prior coloring results are read."""
    base = prior_plan()
    same(base, read_report(path(PRIOR, "plan.json")), "prior manifest drift")
    files = base["sources"]
    for file in (Path(__file__), ROOT / "docs/BARRIER_DECISIONS_PROTOCOL-2026-12-23.md",
                 path(PRIOR, "geometry.json.gz"), path(PRIOR, "plan.json")):
        ref = reference(file)
        files[ref["path"]] = ref["sha256"]
    return {"sources": files, "drawing": base["drawing"], "version": "barrier-decisions-v1",
            "step_limit": 32, "node_limit": 1000000, "soft_seconds": 600, "node_seconds": 60,
            "seed": None, "cases": [{"family": "barrier", "strokes": i, "id": i, "mode": "off",
            "extra": {}, "control": "prefix", "input_sha256": key}
            for i, key in enumerate(base["prefix_hashes"])]}


def geometries(plan):
    """Re-export all inputs and match every raw problem against the geometric certificate."""
    sealed = read_report(path(PRIOR, "geometry.json.gz"))
    require(sealed["status"] == "passed" and sealed["plan"] == reference(path(PRIOR, "plan.json"))
            and not sealed["coloring_performed"], "prior geometry seal")
    doc = plan["drawing"]
    inputs = [{"key": spec["input_sha256"], "document": dict(doc, strokes=doc["strokes"][:i])}
              for i, spec in enumerate(plan["cases"])]
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
                          input=json.dumps({"cases": inputs}), capture_output=True,
                          text=True, encoding="utf-8", check=True, timeout=plan["node_seconds"])
    batch = json.loads(proc.stdout)
    require(len(batch["results"]) == 31 and not batch["coloring_performed"], "geometry batch")
    rows = []
    for spec, source, item, old in zip(plan["cases"], inputs, batch["results"], sealed["prefixes"]):
        require(item["key"] == source["key"] == digest(source["document"])
                and item["status"] == "geometry_ok" and not item["coloring_performed"], "bad export")
        g = item["geometry"]
        require(digest(g) == old["geometry_sha256"], "geometry changed")
        data = adapt_exported_geometry(g, anchors=old["raw"]["anchors"], drawing=source["document"])
        same(old["raw"], data["contact_document"], "raw problem changed")
        audit, edges = audit_geometry(g, data)
        require(audit["passed"] and audit == old["audit"], "geometry audit")
        rows.append({**spec, "audit": audit, "edges": [list(e) for e in edges], "adapted": data})
    return {"identities": {"barrier": sealed["final"]}, "cases": rows}


def produce(stem, plan, deadline):
    """Archive the exact adapted inputs before the first unmodified solver call."""
    from scripts.quaternary_nogood_ablation import solve_ablation
    inputs = geometries(plan)
    geo_file = path(stem, "inputs.json.gz")
    write_new(geo_file, inputs)
    same(read_report(geo_file), inputs, "geometry readback")
    records = []
    for row in inputs["cases"]:
        deadline()
        data, start = row["adapted"], monotonic()
        result = solve_ablation(data["contact_document"], geometry=data["geometry"], adapted=data,
                                step_limit=plan["step_limit"], mode="off")
        records.append({"id": row["id"], "seconds": monotonic()-start, "input_sha256": digest(row),
                        "result": result})
    saved = path(stem, "runs.json.gz")
    write_new(saved, records)
    same(read_report(saved), records, "run readback")
    deadline()
    index = {"files": [reference(f) for f in (path(stem, "plan.json.gz"), geo_file, saved)],
             "cases": len(records), "seconds": sum(r["seconds"] for r in records)}
    require(index["cases"] == 31, "missing production cases")
    write_new(path(stem, "index.json"), index)
    print(index)


def barrier(stem, plan):
    """Reject incomplete or changed archives before any exact query."""
    index_file = path(stem, "index.json")
    index = read_report(index_file)
    files = [path(stem, s) for s in ("plan.json.gz", "inputs.json.gz", "runs.json.gz")]
    same(index["files"], [reference(f) for f in files], "archive digest mismatch")
    geo, runs = [read_report(f) for f in files[1:]]
    same(geo, geometries(plan), "independent plan re-export")
    require(index["cases"] == len(geo["cases"]) == len(runs) == 31, "incomplete archive")
    for i, (row, record) in enumerate(zip(geo["cases"], runs)):
        require(row["id"] == record["id"] == i and digest(row) == record["input_sha256"],
                "ordered row binding")
    return reference(index_file), geo, runs


def verify(stem, plan, report, deadline):
    """Call the reference auditor with its raw enumeration bound raised by one."""
    ref, geo, runs = barrier(stem, plan)
    from scripts import check_octahedron_trajectory as checker

    class Eleven(checker.Enumeration):
        """Copy the reference initializer with the sole change 10 -> 11 free faces."""

        def __init__(self, raw, expected_edges):
            self.sides = raw["sides"]
            self.n = len(self.sides)
            self.edges = sorted({tuple(sorted((self.sides.index(e["left"]), self.sides.index(e["right"]))))
                                 for e in raw["lines"] if e["kind"] == "separator" and e["left"] != e["right"]})
            same([list(e) for e in self.edges], expected_edges, "edge set mismatch")
            earlier = [[i for i, j in self.edges if j == k] for k in range(self.n)]
            pins = raw["anchors"]
            require(self.n-len(pins) <= 11 and not raw["states"], "unexpected initial problem")
            self.masks = {(v, a): 0 for v in self.sides for a in K}
            self.count = 0

            def visit(word):
                """Only an edge with both endpoints already assigned can prune a branch."""
                k = len(word)
                if k == self.n:
                    bit = 1 << self.count
                    for v, a in zip(self.sides, word):
                        self.masks[v, a] |= bit
                    self.count += 1
                    return
                v = self.sides[k]
                for a in ((pins[v],) if v in pins else K):
                    if all(word[i] != a for i in earlier[k]):
                        visit(word + (a,))

            visit(())

    report.update(index=ref, identities=geo["identities"], cases=[])
    # Substitute only the exhaustive enumeration in this private checking process.
    with patch.object(checker, "Enumeration", Eleven):
        for row, record in zip(geo["cases"], runs):
            deadline()
            case = checker.audit_case(plan, row, record, deadline)
            case.update(family="barrier", control="prefix", geometry_audit=row["audit"])
            report["cases"].append(case)
    cases = report["cases"]
    phases = [p for case in cases for p in case["phases"]]
    totals = {"cases": len(cases), "phases": len(phases),
              "premises": sum(len(c["premises"]) for c in cases),
              "commits": sum(e["kind"] == "commit" for c in cases for e in c["events"]),
              "losses": sum(c["first_loss"] is not None for c in cases),
              "solved": sum(c["final_status"] == "solved" for c in cases),
              "conflicts": sum(bool(p.get("logical_empty")) for p in phases)}
    for key in ("exact_matrices", "rejections", "choices_with_excess"):
        totals[key] = sum(c[key] for c in cases)
    for key in ("missing_unary", "missing_pairs", "extra_unary", "extra_pairs"):
        totals[key] = sum(p.get(key, 0) for p in phases)
    report["totals"] = totals
    same(ref, barrier(stem, plan)[0], "archive changed")
    same(plan, manifest(), "manifest changed")
    deadline()
    require(not totals["missing_unary"] and not totals["missing_pairs"], "lost support")
    require(not totals["losses"] and totals["solved"] == 31, "decision or terminal failure")


def main():
    """Create each artifact exclusively, refusing to replace frozen evidence."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--stem", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    stem = args.stem.resolve()
    plan_file = path(stem, "plan.json.gz")
    if args.output and args.stage != "check":
        parser.error("only check accepts --output")
    started = monotonic()
    plan = manifest()

    def deadline():
        """No resource-limited result counts as success or UNSAT."""
        if monotonic() - started > plan["soft_seconds"]:
            raise TimeoutError("soft limit")

    if args.stage == "prepare":
        deadline()
        write_new(plan_file, plan)
        print(reference(plan_file), len(plan["sources"]), "sources")
        return 0
    same(read_report(plan_file), plan, "manifest drift")
    if args.stage == "produce":
        produce(stem, plan, deadline)
        return 0
    out = args.output or path(stem, "check.json")
    require(not out.exists(), "choose a fresh output")
    report = {"status": "incomplete", "plan": reference(plan_file), "seed": None,
              "oracle_feedback": False, "stage": args.stage}
    try:
        verify(stem, plan, report, deadline)
        report["status"] = "passed"
    except (TimeoutError, MemoryError, subprocess.TimeoutExpired) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (ValueError, AssertionError) as exc:
        print("disagreement:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    report["seconds"] = monotonic()-started
    write_new(out, report)
    same(read_report(out), report, "report readback")
    print(report["status"], report.get("totals", {}), reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
