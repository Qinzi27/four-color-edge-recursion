"""Post-freeze supplemental check of the old odd-cycle EQ rule's coverage.

This script is deliberately outside the 320 frozen formal sources. It binds
the completed producer checkpoint and all scope shards before learning any
old EQ certificate. It does not rerun the old full production algorithm or
the new pair-probe producer and performs no oracle/assignment enumeration.
Run again with --output pointing to a fresh filename; existing outputs are
never replaced.
"""

from argparse import ArgumentParser
from collections import Counter
from contextlib import ExitStack
from copy import deepcopy
from pathlib import Path
import sys
import time
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import quaternary_scoped_nogoods as core
from scripts.quaternary_odd_cycle_eq import learn_odd_cycle_equalities, verify_odd_cycle_equalities
from scripts.validate_quaternary_scoped_nogoods import (
    VERSION as FORMAL_VERSION, bound_manifest, bound_reference, checksum,
    digest, read_report, reference, require, row_scope, same, write_new,
)


VERSION = "quaternary-scoped-nogoods-old-eq-supplement-v1"
MANIFEST = "outputs/quaternary-scoped-nogoods-manifest-2026-10-04.json.gz"
PRODUCER = "outputs/quaternary-scoped-nogoods-2026-10-04.json.gz.producer.json.gz"
DEFAULT_OUTPUT = "outputs/quaternary-scoped-nogoods-baseline-review-2026-10-04.json"


def forbidden_call(*args, **kwargs):
    """Fail closed if a forbidden producer or oracle is accidentally invoked."""
    raise AssertionError("supplement forbids oracle and full/pair producer calls")


def source_bindings():
    """Bind the supplement and its directly used, frozen implementation sources."""
    names = [Path(__file__).resolve().relative_to(ROOT).as_posix(),
             "scripts/quaternary_odd_cycle_eq.py", "scripts/quaternary_contact_model.py",
             "scripts/quaternary_scoped_nogoods.py", "scripts/validate_quaternary_scoped_nogoods.py"]
    return {name: checksum(ROOT / name) for name in names}


def merged_literals(scope, pair):
    """Combine all explicit premises without overwriting contradictory literals."""
    result = {}
    for source in (scope["document"].get("anchors", {}), scope["commitments"],
                   scope["assumptions"], dict(pair)):
        for side, color in source.items():
            require(type(color) is int and 1 <= color <= 4, "invalid explicit color")
            require(side not in result or result[side] == color, "conflicting literal merge")
            result[side] = color
    return result


def review():
    """Bind all saved evidence, then test only old EQ plus explicit literals."""
    started = time.perf_counter()
    direct_sources = source_bindings()
    manifest = bound_manifest(ROOT / MANIFEST)
    producer = read_report(ROOT / PRODUCER)
    require(set(producer) == {"version", "manifest_sha256", "status", "checkpoints", "scopes",
                         "raw_assignment_enumerations_before_checkpoint", "oracle_feedback", "producer_seconds"},
         "producer index fields")
    same([producer["version"], producer["manifest_sha256"], producer["status"], producer["scopes"],
          producer["raw_assignment_enumerations_before_checkpoint"], producer["oracle_feedback"]],
         [FORMAL_VERSION, checksum(ROOT / MANIFEST), "complete", len(manifest["census"]), 0, False],
         "producer checkpoint binding")
    refs = producer["checkpoints"]
    require(type(refs) is list and len(refs) == len(manifest["census"]), "shard coverage")
    require(len({item["path"] for item in refs}) == len(refs), "duplicate scope shard")
    documents, learned_rows, all_probe_count = {}, [], 0
    # Every shard is byte-bound before the first call to the old rule learner.
    for census_row, ref in zip(manifest["census"], refs):
        saved = bound_reference(ref)
        require(set(saved) == {"id", "input_sha256", "base", "pairs", "probes", "overlay", "producer_seconds"},
             "scope shard fields")
        same([saved["id"], saved["input_sha256"]], [census_row["id"], digest(census_row)], "shard input binding")
        scope = row_scope(census_row)
        same(saved["base"]["scope"], scope, "saved scope binding")
        same([probe["pair"] for probe in saved["probes"]], saved["pairs"], "saved probe coverage")
        all_probe_count += len(saved["probes"])
        clauses = []
        for probe in saved["probes"]:
            require(probe["status"] in ("learned", "inconclusive"), "unknown probe status")
            if probe["status"] != "learned":
                continue
            same(probe["base"], saved["base"], "learned probe original base")
            audited = core.verify_probe(probe, scope)
            require(audited["passed"] is True and audited["status"] == "learned", "learned proof replay")
            proof_hash = digest(probe)
            clauses.append({"pair": probe["pair"], "proof_sha256": proof_hash})
            document_hash = digest(scope["document"])
            if document_hash in documents:
                same(documents[document_hash], scope["document"], "raw document hash collision")
            documents[document_hash] = deepcopy(scope["document"])
            learned_rows.append({"scope_id": census_row["id"], "graph_id": census_row["graph_id"],
                                 "role": census_row["role"], "scope": deepcopy(scope),
                                 "pair": deepcopy(probe["pair"]), "proof_sha256": proof_hash,
                                 "raw_document_sha256": document_hash})
        same(saved["overlay"]["clauses"], clauses, "learned overlay proof coverage")
    old_results, learner_calls, checker_calls = {}, 0, 0
    for document_hash, document in sorted(documents.items()):
        learned = learn_odd_cycle_equalities(document)
        learner_calls += 1
        checked = verify_odd_cycle_equalities(document, learned)
        checker_calls += 1
        require(checked["passed"] is True, "old EQ independent checker failed")
        old_results[document_hash] = {"raw_document": document, "learned": learned, "checked": checked}
    counts_by_role, counts_by_graph = Counter(), Counter()
    covered = 0
    for row in learned_rows:
        literals = merged_literals(row["scope"], row["pair"])
        equalities = old_results[row["raw_document_sha256"]]["learned"]["equal_names"]
        violations = [{"equal_sides": [left, right], "explicit_names": [literals[left], literals[right]]}
                      for left, right in equalities if left in literals and right in literals
                      and literals[left] != literals[right]]
        row["all_explicit_literals"] = literals
        row["violated_old_equalities"] = violations
        row["covered_by_old_eq_and_explicit_literals"] = bool(violations)
        covered += bool(violations)
        counts_by_role[row["role"]] += bool(violations)
        counts_by_graph[row["graph_id"]] += bool(violations)
    # Recheck exact sources and artifact bytes after the supplemental computation.
    same(source_bindings(), direct_sources, "supplement source drift")
    same(bound_manifest(ROOT / MANIFEST), manifest, "manifest/source drift")
    same(read_report(ROOT / PRODUCER), producer, "producer index drift")
    for ref in refs:
        same(checksum(ROOT / ref["path"]), ref["sha256"], "scope shard drift")
    return {"version": VERSION, "stage": "post-freeze supplemental baseline coverage review",
            "formal_sources_modified": False, "passed": True,
            "scope": "Old shared-odd-cycle EQ certificates plus raw anchors, caller commitments, temporary assumptions and pair literals only; no old full-producer rerun.",
            "parents": {"manifest": reference(ROOT / MANIFEST), "producer_index": reference(ROOT / PRODUCER)},
            "direct_source_sha256": direct_sources, "frozen_source_count_verified": len(manifest["source_sha256"]),
            "bound_shards": refs, "bound_scope_count": len(refs), "bound_probe_count": all_probe_count,
            "distinct_raw_documents_with_learned_pairs": len(documents),
            "old_eq_evidence_by_raw_document_sha256": old_results,
            "learned_records": learned_rows,
            "summary": {"learned_pairs_reviewed": len(learned_rows), "covered_by_old_eq": covered,
                        "not_covered_by_this_check": len(learned_rows) - covered,
                        "covered_by_role": dict(counts_by_role), "covered_by_graph": dict(counts_by_graph)},
            "calls": {"old_eq_learner": learner_calls, "old_eq_checker": checker_calls,
                      "saved_probe_checker": len(learned_rows), "oracle": 0, "assignment_enumeration": 0,
                      "old_full_producer": 0, "new_pair_producer": 0},
            "limitation": "Coverage establishes that these pair contradictions are already consequences of the old EQ rule and explicit premises; it does not measure old workflow runtime or a new production-path gain.",
            "elapsed_seconds": time.perf_counter() - started}


def main():
    """Run guarded supplemental work and create one new, auditable JSON result."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    output = Path(args.output)
    if not output.is_absolute():
        output = ROOT / output
    require(not output.exists(), "supplement output already exists; choose a new filename")
    with ExitStack() as stack:
        guarded = []
        for name, module in list(sys.modules.items()):
            if module is not None and name.startswith("scripts."):
                for attribute in ("solve_exact", "verify_exact_result"):
                    if hasattr(module, attribute):
                        guarded.append(name + "." + attribute)
                        stack.enter_context(patch.object(module, attribute, side_effect=forbidden_call))
        stack.enter_context(patch.object(core, "propagate_owned_contacts", side_effect=forbidden_call))
        result = review()
        result["guarded_oracle_aliases"] = guarded
        write_new(output, result)
    print(result["summary"])
    print({"calls": result["calls"], "elapsed_seconds": result["elapsed_seconds"],
           "output_sha256": checksum(output)})


if __name__ == "__main__":
    main()
