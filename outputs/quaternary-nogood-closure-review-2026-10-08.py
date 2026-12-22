"""Supplement the frozen history experiment with exhaustive small raw scopes.

Reuse all 243 previously saved raw-scope bases and the 84 structural nogoods.
No new conditional probe is run and no old oracle classification selects data.
Save all new relation closures before enumerating raw complete assignments.
The script is a separately hash-bound supplement, outside the 327-source main
history protocol. These are previously used rule controls, not blind graphs.
"""

from argparse import ArgumentParser
from contextlib import ExitStack
from pathlib import Path
import sys
import time
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import quaternary_nogood_closure as closure
from scripts import validate_quaternary_scoped_nogoods as old

VERSION = "raw-scope-closure-preservation-supplement-v1"
MANIFEST = "outputs/quaternary-scoped-nogoods-manifest-2026-10-04.json.gz"
PRODUCER = "outputs/quaternary-scoped-nogoods-2026-10-04.json.gz.producer.json.gz"
MAIN_MANIFEST = "outputs/quaternary-history-nogoods-manifest-2026-10-08.json.gz"


def forbidden(*args, **kwargs):
    """Raise if supplemental replay accidentally reruns search or pair probes."""
    raise AssertionError("supplement forbids exact search and contact/pair producers")


def source_bindings():
    """Bind the supplemental script and every source in the main frozen tree."""
    main = old.read_report(ROOT / MAIN_MANIFEST)
    sources = main["source_sha256"]
    old.require(len(sources) == 327, "expected main 327-source freeze")
    for name, expected in sources.items():
        old.same(old.checksum(ROOT / name), expected, "frozen source changed: " + name)
    name = Path(__file__).resolve().relative_to(ROOT).as_posix()
    return {**sources, name: old.checksum(Path(__file__))}


def run(output):
    """Produce a saved closure checkpoint, then audit every raw legal coloring."""
    started = time.perf_counter()
    old.require(not output.exists(), "supplement output exists")
    closure_path = output.with_name(output.name + ".closures.json.gz")
    old.require(not closure_path.exists(), "supplement closure checkpoint exists")
    parents_refs = [old.reference(ROOT / name) for name in (MANIFEST, PRODUCER, MAIN_MANIFEST)]
    sources = source_bindings()
    manifest = old.bound_manifest(ROOT / MANIFEST)
    index = old.read_report(ROOT / PRODUCER)
    old.same([index["version"], index["manifest_sha256"], index["status"],
              index["scopes"], index["raw_assignment_enumerations_before_checkpoint"],
              index["oracle_feedback"]],
             [old.VERSION, old.checksum(ROOT / MANIFEST), "complete", 243, 0, False],
             "parent producer binding")
    refs = index["checkpoints"]
    old.require(len(refs) == len(manifest["census"]) == 243, "parent scope coverage")
    old.require(len({ref["path"] for ref in refs}) == 243, "duplicate parent shards")
    parents = [old.bound_reference(ref) for ref in refs]
    produced = []
    for row, saved in zip(manifest["census"], parents):
        old.same([saved["id"], saved["input_sha256"], saved["base"]["scope"]],
                 [row["id"], old.digest(row), old.row_scope(row)], "parent scope binding")
        old.same(saved["pairs"], old.independent_pairs(saved["base"]), "parent pair census")
        old.same([probe["pair"] for probe in saved["probes"]], saved["pairs"], "parent pair coverage")
        old.require(all(probe["status"] in ("learned", "inconclusive")
                        for probe in saved["probes"]), "parent probe status")
        learned = [probe for probe in saved["probes"] if probe["status"] == "learned"]
        result = closure.propagate_scoped_nogoods(saved["base"], learned)
        old.same(result["overlay"], saved["overlay"], "parent learned overlay")
        produced.append({"id": row["id"], "evidence": result})
    for ref in parents_refs:
        old.same(old.checksum(ROOT / ref["path"]), ref["sha256"], "parent changed during closure production")
    checkpoint = {"version": VERSION, "source_sha256": sources,
                  "parents": parents_refs,
                  "parent_shards": refs, "scopes": produced,
                  "raw_enumerations_before_checkpoint": 0, "new_pair_calls": 0}
    old.write_new(closure_path, checkpoint)
    # This persisted checkpoint is the explicit barrier before raw enumeration.
    rows = []
    for row, saved in zip(manifest["census"], produced):
        result = saved["evidence"]
        replay = closure.audit_scoped_nogoods(result, old.row_scope(row))
        assignments = old.raw_assignments(row)
        old.preserve(assignments, row["document"]["sides"],
                     {"side_order": row["document"]["sides"], "domains": result["domains"],
                      "relations": result["closure"]["relations"], "status": result["status"]})
        base = result["base"]["outcome"]
        unary = sum(len(set(before) - set(after))
                    for before, after in zip(base["domains"], result["domains"]))
        n = len(base["domains"])
        binary = sum((base["relations"][i][j] & ~result["closure"]["relations"][i][j]).bit_count()
                     for i in range(n) for j in range(i + 1, n))
        cascade = sum((result["overlay"]["relations"][i][j]
                       & ~result["closure"]["relations"][i][j]).bit_count()
                      for i in range(n) for j in range(i + 1, n))
        rows.append({"id": row["id"], "graph_id": row["graph_id"], "role": row["role"],
                     "assignment_candidates": 4 ** n, "legal_assignments": len(assignments),
                     "learned": len(result["records"]), "new_unary_deletions": unary,
                     "new_binary_deletions": binary, "closure_cascade_binary_deletions": cascade,
                     "trace_steps": replay["trace_steps_checked"],
                     "status": result["status"], "legal_deletions": 0})
    old.same(source_bindings(), sources, "source drift during supplement")
    for ref in refs + parents_refs:
        old.same(old.checksum(ROOT / ref["path"]), ref["sha256"], "parent shard drift")
    sums = ("assignment_candidates", "legal_assignments", "learned", "new_unary_deletions",
            "new_binary_deletions", "closure_cascade_binary_deletions", "trace_steps", "legal_deletions")
    summary = {key: sum(row[key] for row in rows) for key in sums}
    summary.update(scopes=len(rows), scopes_with_unary_deletions=sum(row["new_unary_deletions"] > 0 for row in rows),
                   new_pair_calls=0, exact_solver_calls=0, closure_producer_calls=len(rows),
                   raw_assignment_enumerations=len(rows),
                   passed=True)
    report = {"version": VERSION, "stage": "separate post-freeze rule-layer control",
              "source_sha256": sources, "closure_checkpoint": old.reference(closure_path),
              "summary": summary, "rows": rows, "elapsed_seconds": time.perf_counter() - started,
              "limitation": "Previously used 243 raw scopes, not 36 actual-history prefixes or unseen validation. "
                            "Reusing old odd-cycle implications demonstrates closure plumbing, not new mathematical coverage."}
    old.write_new(output, report)
    return summary


def main():
    """Run guarded work with unique output names; keep every saved checkpoint."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    output = args.output if args.output.is_absolute() else ROOT / args.output
    with ExitStack() as stack:
        # Only relation closure is intentionally rerun. Literal enumeration is
        # offline; all exact solver and contact/pair producer aliases are denied.
        names = ("solve_exact", "probe_pair", "probe_history_pair", "propagate_owned_contacts",
                 "propagate_saturation_contacts", "run_triangle_saturation", "run_owned_low_color")
        for name, module in list(sys.modules.items()):
            if module is not None and name.startswith("scripts."):
                for attribute in names:
                    if hasattr(module, attribute):
                        stack.enter_context(patch.object(module, attribute, forbidden))
        print(old.canonical(run(output)))


if __name__ == "__main__":
    main()
