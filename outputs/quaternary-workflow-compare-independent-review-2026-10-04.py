"""Independently inspect full-workflow comparator integration using only stdlib.

Only Python's standard library is used. This script imports no project module,
does not run algorithms or an oracle, and does not remeasure historical clocks.
It compares both modes against complete previous owned outputs, reconstructs
declarations and arithmetic, and writes its receipt with exclusive creation.
"""

from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
from pathlib import Path
from statistics import median
import argparse
import ast
from copy import deepcopy
import gzip
import json
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "outputs/quaternary-workflow-compare-"
MANIFEST = PREFIX + "manifest-2026-10-04.json.gz"
COMPARISON = PREFIX + "comparison-2026-10-04.json"
MODES = ("legacy", "canonical")
REPORTS = {mode: PREFIX + mode + "-2026-10-04.json.gz" for mode in MODES}
CHECKS = {mode: PREFIX + mode + "-check-2026-10-04.json" for mode in MODES}
DESTINATION = PREFIX + "independent-review-2026-10-04.json"
PARENT = "outputs/quaternary-triangle-saturation-owned-"
PARENT_PATHS = (PARENT + "manifest-2026-10-03.json.gz", PARENT + "2026-10-03.json.gz",
                PARENT + "check-2026-10-03.json")
FIELDS = ("closure_calls", "outer_rounds", "old_direct_deepcopies",
          "new_direct_deepcopies", "eliminated_direct_deepcopies")
REFERENCES = {}
CANONICAL_PATHS = tuple("outputs/quaternary-canonical-compare-" + suffix for suffix in (
    "manifest-2026-10-04.json.gz", "2026-10-04.json.gz", "check-2026-10-04.json",
    "independent-review-2026-10-04.json", "timer-metadata-note-2026-10-04.json"))
VERSION = "quaternary-workflow-compare-v1"
MODE_PLAN = {"order": list(MODES), "complete_workflows_per_mode": 1,
             "purpose": "exploratory integration timing; no balanced-order or repeated-run estimate"}
SCOPE = ("Fresh sequential replay in legacy then canonical mode, one complete workflow per mode. "
         "Only paired expectation construction and four actual comparisons differ. "
         "Entry binding, atomic evidence publication and one original saved check are included. "
         "Imports, prepare, tests, UTC metadata, terminal ledger materialization, outer receipt "
         "construction/publication and later independent checks are excluded. "
         "No warmup, profiling, added cross-group cache, resumption or new oracle searches.")
COUNTS = {"drawings": 537, "eligibility": {"geometry_error": 12, "ready": 488,
          "geometry_audit_error": 37}, "scenes": 975, "diagnostics": 1846, "rule_cases": 6120}
RESOURCES = {"workers": 1, "paired_repetitions": 2, "decision_limit": 128,
             "probe_limit": 8192, "oracle_searches": 0, "rule_batch_size": 128,
             "rule_calls_per_version": 1, "warmup_calls": 0, "work_log": False, "profiling": False}


def require(condition, message):
    """Preserve verification under optimized Python without assert statements."""
    if not condition:
        raise AssertionError(message)


def encoded(value):
    """Canonical JSON retains all output fields and distinguishes scalar types."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def equal(actual, expected, label):
    """Compare complete canonical values, rather than a selected final state."""
    require(encoded(actual) == encoded(expected), label)


def digest(value):
    """Reimplement the declared portable JSON SHA-256 convention."""
    return sha256(encoded(value)).hexdigest()


def location(name):
    """Reject nonportable and escaping paths without storing machine paths."""
    path = Path(name)
    require(type(name) is str and not path.is_absolute() and ".." not in path.parts
            and ":" not in name and "\\" not in name, "nonportable artifact path")
    return ROOT / path


def file_hash(name):
    """Stream physical bytes independently of every project hash utility."""
    value = sha256()
    with location(name).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def read(name):
    """Read an existing portable JSON/gzip artifact without changing it."""
    opener = gzip.open if name.endswith(".gz") else open
    with opener(location(name), "rt", encoding="utf-8") as stream:
        return json.load(stream)


def bound(ref):
    """Check physical bytes before reading a referenced saved artifact."""
    equal(sorted(ref), ["path", "sha256"], "reference fields")
    actual = file_hash(ref["path"])
    equal(actual, ref["sha256"], "reference SHA-256: " + ref["path"])
    if ref["path"] in REFERENCES:
        equal(actual, REFERENCES[ref["path"]], "repeated reference drift")
    REFERENCES[ref["path"]] = actual
    return read(ref["path"])


def verify_bytes(mapping):
    """Verify frozen source/input bytes at both review boundaries."""
    for name, expected in mapping.items():
        equal(file_hash(name), expected, "frozen bytes: " + name)


def declaration(parent):
    """Expand the phase sequence directly from saved input declarations."""
    rows, rules = parent["records"], parent["rules"]
    counts = {"drawings": len(rows), "eligibility": dict(Counter(r["eligibility"] for r in rows)),
              "scenes": sum(len(r["scenes"]) for r in rows),
              "diagnostics": sum(sum(r["diagnostic_counts"].values()) for r in rows),
              "rule_cases": len(rules)}
    phases = ["entry_binding"]
    for i, row in enumerate(rows):
        phases.append("archive_context")
        for j, scene in enumerate(row["scenes"]):
            jobs = [("production", i + j)]
            jobs.extend(("diagnostic", i + j + k)
                        for k in range(row["diagnostic_counts"].get(scene["id"], 0)))
            for kind, parity in jobs:
                phases.append("paired_expected_hash")
                for repeat in range(2):
                    names = ("old", "owned") if (repeat + parity) % 2 == 0 else ("owned", "old")
                    for name in names:
                        phases += [kind + "_" + name, "paired_compare_hash"]
        phases += ["online_drawing_verify", "checkpoint_write", "checkpoint_reference_hash"]
    for offset in range(0, len(rules), 128):
        for _ in rules[offset:offset + 128]:
            phases += ["rule_old", "rule_owned", "rule_compare_hash"]
        phases += ["online_rule_verify", "checkpoint_write", "checkpoint_reference_hash"]
    phases += ["final_binding", "summary", "paired_report_write", "saved_check",
               "artifact_reference_hash", "artifact_reference_hash", "post_check_binding"]
    return counts, phases


def accounting(ledger, phase_order, main):
    """Reconstruct disjoint integer intervals, totals, boundaries and shares."""
    equal(sorted(ledger), sorted(("wall_ns", "records", "stages", "measured_ns", "unassigned_ns")),
          "ledger fields")
    wall = ledger["wall_ns"]
    require(type(wall) is int and wall >= 0, "wall nanoseconds")
    require(type(ledger["records"]) is list, "ledger records list")
    records, totals, previous = ledger["records"], {}, 0
    for record in records:
        equal(sorted(record), ["end_ns", "ok", "stage", "start_ns"], "ledger record fields")
        require(type(record["stage"]) is str and re.fullmatch("[a-z][a-z0-9_]*", record["stage"]),
                "portable phase label")
        start, end = record["start_ns"], record["end_ns"]
        require(type(start) is int and type(end) is int and previous <= start <= end <= wall,
                "ordered nonoverlapping nonnegative phase boundaries")
        require(record["ok"] is True, "phase did not complete successfully")
        group = totals.setdefault(record["stage"], {"count": 0, "elapsed_ns": 0, "failed": 0})
        group["count"] += 1
        group["elapsed_ns"] += end - start
        previous = end
    equal([r["stage"] for r in records], phase_order, "complete chronological phase sequence")
    equal(totals, ledger["stages"], "independently reconstructed stage totals")
    equal({k: v["count"] for k, v in totals.items()}, dict(Counter(phase_order)), "phase counts")
    measured = sum(r["end_ns"] - r["start_ns"] for r in records)
    equal([ledger["measured_ns"], ledger["unassigned_ns"]], [measured, wall - measured],
          "exclusive wall accounting")
    equal(sorted(main), ["end_ns", "start_ns"], "main interval fields")
    a, b = main["start_ns"], main["end_ns"]
    require(type(a) is int and type(b) is int and 0 <= a <= b <= wall, "main interval values")
    require(records[0]["end_ns"] <= a <= records[1]["start_ns"], "main start boundary")
    summary_index = phase_order.index("summary")
    require(records[summary_index]["end_ns"] <= b <= records[summary_index + 1]["start_ns"],
            "main end boundary")
    main_records = records[1:summary_index + 1]
    require(all(a <= r["start_ns"] <= r["end_ns"] <= b for r in main_records), "main stage containment")
    main_totals = Counter()
    for record in main_records:
        main_totals[record["stage"]] += record["end_ns"] - record["start_ns"]
    main_ns = b - a
    main_measured = sum(main_totals.values())
    require(0 <= main_measured <= main_ns, "main exclusive accounting")
    rows = []
    for stage, total in totals.items():
        rows.append({"stage": stage, **total, "seconds": total["elapsed_ns"] / 1e9,
                     "percent_of_total_wall": 100 * total["elapsed_ns"] / wall if wall else None,
                     "main_elapsed_ns": main_totals.get(stage, 0),
                     "percent_of_main_wall": 100 * main_totals.get(stage, 0) / main_ns if main_ns else None})
    rows.sort(key=lambda item: (-item["elapsed_ns"], item["stage"]))
    return {"wall_ns": wall, "wall_seconds": wall / 1e9, "measured_ns": measured,
            "unassigned_ns": wall - measured, "unassigned_seconds": (wall - measured) / 1e9,
            "unassigned_percent_of_total_wall": 100 * (wall - measured) / wall if wall else None,
            "main_ns": main_ns, "main_seconds": main_ns / 1e9, "main_measured_ns": main_measured,
            "main_unassigned_ns": main_ns - main_measured,
            "main_unassigned_seconds": (main_ns - main_measured) / 1e9,
            "main_unassigned_percent": 100 * (main_ns - main_measured) / main_ns if main_ns else None,
            "phase_records": len(records), "phase_counts": dict(Counter(phase_order)), "stages": rows}


def copies(outcome, production):
    """Rebuild only the declared outer direct-copy counts from complete traces."""
    closures = [phase["outcome"] for phase in outcome["run"]["phases"]] if production else [outcome]
    rounds = 0
    for closure in closures:
        entries = closure["triangle_saturation"]["rounds"]
        require(type(entries) is list and len(entries) > 0, "saved outer rounds")
        rounds += len(entries)
    calls = len(closures)
    return dict(zip(FIELDS, (calls, rounds, 3 * calls + 2 * rounds, 3 * calls + rounds, rounds)))


def clocks(rows, fingerprint, parity, kind, call_intervals, *, consume=True):
    """Check each AB/BA hash and its individual containing outer phase."""
    equal(len(rows), 2, "two timing repetitions")
    for repeat, row in enumerate(rows):
        equal(sorted(row), sorted(("repeat", "order", "old_seconds", "new_seconds", "old_sha256", "new_sha256")),
              "timing row fields")
        expected = ["old", "new"] if (repeat + parity) % 2 == 0 else ["new", "old"]
        equal([row["repeat"], row["order"]], [repeat, expected], "frozen AB/BA order")
        for name in expected:
            seconds = row[name + "_seconds"]
            require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "call seconds")
            equal(row[name + "_sha256"], fingerprint, "full returned output hash")
            if consume:
                outer = next(call_intervals)
                equal(outer["stage"], kind + ("_old" if name == "old" else "_owned"), "individual call phase binding")
                require(seconds <= (outer["end_ns"] - outer["start_ns"]) / 1e9,
                        "individual inner call exceeds containing recorded phase")


def group_summary(items):
    """Recompute precisely the saved aggregation order and ratio denominators."""
    repeats = []
    for repeat in range(2):
        old = sum(item["timings"][repeat]["old_seconds"] for item in items)
        new = sum(item["timings"][repeat]["new_seconds"] for item in items)
        repeats.append({"repeat": repeat, "old_seconds": old, "new_seconds": new,
                        "new_over_old": new / old if old else None})
    ratios = []
    for item in items:
        old = median(row["old_seconds"] for row in item["timings"])
        new = median(row["new_seconds"] for row in item["timings"])
        if old > 0:
            ratios.append(new / old)
    return {"items": len(items), "copy_counts": {k: sum(item["copy_counts"][k] for item in items) for k in FIELDS},
            "paired_repetitions": repeats, "median_item_ratio": median(ratios) if ratios else None}


def checked_receipt(saved, parent, parent_hash, report_hash, summary):
    """Validate saved-check claims and every arithmetic/input binding."""
    equal([saved["manifest_sha256"], saved["report_sha256"]], [parent_hash, report_hash], "saved checker bindings")
    equal(saved["source_sha256"], parent["source_sha256"], "saved checker frozen sources")
    equal(saved["counts"], parent["counts"], "saved checker population")
    equal(saved["summary"], summary, "saved checker full summary")
    for flag in ("passed", "all_producer_outputs_exactly_equal", "all_conditional_outputs_exactly_equal",
                 "all_rule_regression_outputs_exactly_equal", "outer_copy_arithmetic_verified"):
        require(saved[flag] is True, "saved checker flag " + flag)
    equal([saved[k] for k in ("producer_reruns", "propagation_reruns", "detector_reruns", "oracle_searches")],
          [0, 0, 0, 0], "saved checker nonexecution declarations")


def inspect_paired_report(report, prior, parent, parent_hash, costs, ledger, label):
    """Read every full mode body and compare every scientific field to the baseline.

    Both modes compare full bytes to the same immutable prior report, making
    their equality transitive without retaining all full bodies in memory.
    Only declared timing rows differ; fingerprints never replace body equality.
    """
    equal([report["schema_version"], report["version"], report["manifest_sha256"]],
          [1, parent["version"], parent_hash], label + " owned-compatible header")
    new_refs = report["checkpoints"] + report["rule_checkpoints"]
    old_refs = prior["checkpoints"] + prior["rule_checkpoints"]
    equal([len(report["checkpoints"]), len(report["rule_checkpoints"]),
           len(prior["checkpoints"]), len(prior["rule_checkpoints"])],
          [537, 48, 537, 48], label + " full shard coverage")
    require(len({ref["path"] for ref in new_refs}) == 585, "unique mode shards")
    require(not ({ref["path"] for ref in new_refs} & {ref["path"] for ref in old_refs}),
            "new mode cannot reuse old artifact paths")
    call_names = {"production_old", "production_owned", "diagnostic_old", "diagnostic_owned"}
    call_intervals = iter(record for record in ledger["records"] if record["stage"] in call_names)
    production, diagnostics, rule_totals, statuses = [], [], dict.fromkeys(FIELDS, 0), Counter()
    scientific_hashes = []
    for i, (record, new_ref, old_ref) in enumerate(zip(parent["records"], report["checkpoints"], prior["checkpoints"])):
        current, old = bound(new_ref), bound(old_ref)
        for shard in (current, old):
            equal(sorted(shard), ["manifest_sha256", "record_sha256", "result"], "drawing shard fields")
            equal([shard["manifest_sha256"], shard["record_sha256"]],
                  [parent_hash, digest(record)], "drawing immutable input bindings")
            equal(sorted(shard["result"]), ["key", "runs"], "drawing result fields")
            equal(shard["result"]["key"], record["key"], "drawing identity")
            equal([run["scenario"] for run in shard["result"]["runs"]],
                  [scene["id"] for scene in record["scenes"]], "complete scene order")
        scientific_rows = []
        for j, (run, prior_run, scene) in enumerate(zip(current["result"]["runs"], old["result"]["runs"], record["scenes"])):
            names = ("scenario", "result", "timings", "copy_counts", "diagnostics")
            equal(sorted(run), sorted(names), "production row fields")
            equal(sorted(prior_run), sorted(names), "parent production row fields")
            retained = ("scenario", "result", "copy_counts")
            equal({key: run[key] for key in retained}, {key: prior_run[key] for key in retained},
                  "complete production body equality")
            equal(digest(run["result"]), scene["envelope_sha256"], "production envelope hash")
            equal(digest(run["result"]["original_input"]), scene["raw_sha256"], "literal production input")
            equal(run["copy_counts"], copies(run["result"], True), "production direct-copy arithmetic")
            fingerprint = digest(run["result"])
            clocks(run["timings"], fingerprint, i + j, "production", call_intervals)
            clocks(prior_run["timings"], fingerprint, i + j, "production", None, consume=False)
            production.append({key: run[key] for key in ("timings", "copy_counts")})
            expected_count = record["diagnostic_counts"].get(scene["id"], 0)
            equal([len(run["diagnostics"]), len(prior_run["diagnostics"])],
                  [expected_count] * 2, "complete conditional coverage")
            scientific_conditions = []
            for k, (item, previous) in enumerate(zip(run["diagnostics"], prior_run["diagnostics"])):
                equal(sorted(item), sorted(("index", "input_sha256", "outcome", "timings", "copy_counts")),
                      "conditional row fields")
                equal(sorted(previous), sorted(item), "parent conditional row fields")
                science = {key: value for key, value in item.items() if key != "timings"}
                equal(science, {key: value for key, value in previous.items() if key != "timings"},
                      "complete conditional body equality")
                equal([item["index"], item["input_sha256"]],
                      [k, digest(item["outcome"]["original_input"])], "conditional literal input binding")
                equal(item["copy_counts"], copies(item["outcome"], False), "conditional direct-copy arithmetic")
                fingerprint = digest(item["outcome"])
                clocks(item["timings"], fingerprint, i + j + k, "diagnostic", call_intervals)
                clocks(previous["timings"], fingerprint, i + j + k, "diagnostic", None, consume=False)
                diagnostics.append({key: item[key] for key in ("timings", "copy_counts")})
                scientific_conditions.append({**science, "timings": [
                    {key: value for key, value in timing.items() if key not in ("old_seconds", "new_seconds")}
                    for timing in item["timings"]]})
            scientific_rows.append({**{key: run[key] for key in retained}, "diagnostics": scientific_conditions,
                "timings": [{key: value for key, value in timing.items() if key not in ("old_seconds", "new_seconds")}
                            for timing in run["timings"]]})
        scientific_hashes.append(digest({"key": record["key"], "runs": scientific_rows}))
        if (i + 1) % 100 == 0:
            print(json.dumps({"mode": label, "independently_compared_drawings": i + 1}), flush=True)
    require(next(call_intervals, None) is None, "every algorithm phase has a corresponding inner clock")
    rule_count = 0
    for i, (new_ref, old_ref) in enumerate(zip(report["rule_checkpoints"], prior["rule_checkpoints"])):
        current, old = bound(new_ref), bound(old_ref)
        equal(current, old, "complete rule shard equality to previous owned run")
        equal(sorted(current), ["input_sha256", "manifest_sha256", "rows"], "rule shard fields")
        batch = parent["rules"][i * 128:(i + 1) * 128]
        equal([current["manifest_sha256"], current["input_sha256"]],
              [parent_hash, digest(batch)], "rule batch immutable binding")
        equal(len(current["rows"]), len(batch), "rule batch coverage")
        for case, item in zip(batch, current["rows"]):
            equal(sorted(item), sorted(("id", "input_sha256", "source_case_sha256", "baseline", "outcome",
                                       "baseline_sha256", "outcome_sha256", "copy_counts")), "rule row fields")
            equal([item["id"], item["input_sha256"], item["source_case_sha256"]],
                  [case["id"], digest(case["document"]), case["source_case_sha256"]], "rule identities")
            equal(item["baseline"], item["outcome"], "complete old/owned rule equality")
            for field in ("baseline", "outcome"):
                equal(item[field]["original_input"], case["document"], "full rule input")
                equal(item[field + "_sha256"], digest(item[field]), "full rule output hash")
            equal(item["copy_counts"], copies(item["outcome"], False), "rule direct-copy arithmetic")
            for field in FIELDS:
                rule_totals[field] += item["copy_counts"][field]
            statuses[item["outcome"]["status"]] += 1
            rule_count += 1
        scientific_hashes.append(digest(current))
    equal([len(production), len(diagnostics), rule_count], [975, 1846, 6120], "complete population")
    summary = {"production": group_summary(production), "diagnostics": group_summary(diagnostics),
               "rules": {"cases": rule_count, "copy_counts": rule_totals, "status_counts": dict(statuses)}}
    equal(report["summary"], summary, "independently reconstructed paired summary")
    execution = report["execution"]
    equal([execution["workers"], execution["resumed_drawings"], execution["resumed_rule_batches"],
           execution["new_oracle_searches"], execution["environment"]],
          [1, 0, 0, 0, parent["environment"]], "legacy-compatible execution")
    equal(execution["wall_seconds"], costs["main_seconds"], "main clock binding")
    equal(execution["timing_scope"], "prefilter versus owned calls only; no profiling or work_log; "
          "rule regression comparisons untimed; copy counts derived outside timers", "unchanged inner timing scope")
    return {"summary": summary, "scientific_hashes": scientific_hashes,
            "shard_byte_hashes": {ref["path"]: ref["sha256"] for ref in new_refs}}


def comparison_summary(receipts):
    """Rebuild identical denominators for both complete workflow modes."""
    rows = [receipts[mode] for mode in MODES]
    ledgers = [row["ledger"] for row in rows]
    measures = {
        "workflow_wall": [ledger["wall_ns"] for ledger in ledgers],
        "main_interval": [row["main_interval"]["end_ns"] - row["main_interval"]["start_ns"] for row in rows],
        "paired_comparison": [sum(ledger["stages"][name]["elapsed_ns"] for name in
                                  ("paired_expected_hash", "paired_compare_hash")) for ledger in ledgers],
        "saved_check": [ledger["stages"]["saved_check"]["elapsed_ns"] for ledger in ledgers],
        "unassigned": [ledger["unassigned_ns"] for ledger in ledgers]}
    return {name: {"legacy_ns": left, "canonical_ns": right,
                   "canonical_over_legacy": right / left if left else None,
                   "reduction_fraction": 1 - right / left if left else None}
            for name, (left, right) in measures.items()}


def utc_interval(receipt):
    """Check only recorded UTC ordering, never historical clock authenticity."""
    values = [datetime.fromisoformat(receipt[key]) for key in ("started_at_utc", "finished_at_utc")]
    require(all(value.utcoffset() == timezone.utc.utcoffset(value) for value in values), "UTC metadata offset")
    require(values[0] <= values[1], "mode UTC start/end ordering")
    equal([value.isoformat() for value in values],
          [receipt[key] for key in ("started_at_utc", "finished_at_utc")], "canonical UTC strings")
    return values


def audit_clock_sources():
    """Inspect clock imports statically without importing project code."""
    declarations = {}
    for path, expected in (("scripts/quaternary_stage_timer.py", ["perf_counter_ns"]),
                           ("scripts/validate_quaternary_workflow_cost.py", ["perf_counter"]),
                           ("scripts/validate_quaternary_workflow_compare.py", [])):
        tree = ast.parse(location(path).read_text(encoding="utf-8"))
        imports = sorted(alias.name for node in ast.walk(tree)
                         if isinstance(node, ast.ImportFrom) and node.module == "time" for alias in node.names)
        equal(imports, expected, "outer versus inner static clock import")
        declarations[path] = {"sha256": file_hash(path), "time_imports": imports}
    runner = ast.parse(location("scripts/validate_quaternary_workflow_compare.py").read_text(encoding="utf-8"))
    # The frozen runner uses a tuple assignment for two unchanged delegates.
    # Inspect its matching AST elements, without evaluating any project code.
    aliases = []
    for node in ast.walk(runner):
        if not isinstance(node, ast.Assign):
            continue
        for target in node.targets:
            pairs = zip(target.elts, node.value.elts) if (
                isinstance(target, ast.Tuple) and isinstance(node.value, ast.Tuple)) else [(target, node.value)]
            aliases.extend(value for name, value in pairs if isinstance(name, ast.Name) and name.id == "timed_call")
    require(len(aliases) == 1 and isinstance(aliases[0], ast.Attribute)
            and isinstance(aliases[0].value, ast.Name) and aliases[0].value.id == "cost"
            and aliases[0].attr == "timed_call", "new workflow uses frozen old seconds timer")
    return declarations


def main():
    """Bind all immutable evidence, audit both modes, and write a fresh receipt."""
    require(not location(DESTINATION).exists(), "independent review already exists")
    script = Path(__file__).relative_to(ROOT).as_posix()
    script_hash = file_hash(script)
    manifest, comparison = read(MANIFEST), read(COMPARISON)
    mh, comparison_hash = file_hash(MANIFEST), file_hash(COMPARISON)
    equal([manifest["schema_version"], manifest["version"]], [1, VERSION], "new manifest identity")
    equal(len(manifest["source_sha256"]), 315, "315 frozen sources")
    equal(sorted(manifest["input_sha256"]), sorted(CANONICAL_PATHS + PARENT_PATHS), "eight direct inputs")
    verify_bytes(manifest["source_sha256"])
    verify_bytes(manifest["input_sha256"])
    canonical_manifest, canonical_report, canonical_check, canonical_review, note = [read(path) for path in CANONICAL_PATHS]
    cmh, crh, cch = [manifest["input_sha256"][path] for path in CANONICAL_PATHS[:3]]
    equal(len(canonical_manifest["source_sha256"]), 312, "312 preserved sources")
    equal({path: manifest["source_sha256"][path] for path in canonical_manifest["source_sha256"]},
          canonical_manifest["source_sha256"], "all 312 source bytes preserved")
    equal(sorted(set(manifest["source_sha256"]) - set(canonical_manifest["source_sha256"])), sorted((
        "scripts/validate_quaternary_workflow_compare.py", "tests/test_validate_quaternary_workflow_compare.py",
        "docs/QUATERNARY_WORKFLOW_COMPARE_PROTOCOL-2026-10-04.md")), "three new frozen sources")
    for value in (canonical_report, canonical_check, canonical_review, note):
        equal(value["manifest_sha256"], cmh, "local comparator manifest binding")
    for value in (canonical_check, canonical_review, note):
        equal(value["report_sha256"], crh, "local comparator report binding")
    equal(canonical_review["check_sha256"], cch, "local comparator independent check binding")
    equal(canonical_check["source_sha256"], canonical_manifest["source_sha256"], "local comparator checked sources")
    for value in (canonical_check, canonical_review):
        require(value["passed"] is True, "local comparator prior check passed")
        equal(value["counts"], COUNTS, "local comparator population")
    for flag in ("all_complete_saved_outputs_equal", "all_hashes_preserved", "coverage_and_recorded_timings_verified"):
        require(canonical_check[flag] is True, "local checker claim " + flag)
    for flag in ("all_frozen_sources_and_direct_input_bytes_verified", "all_complete_saved_expected_actual_bodies_equal",
                 "all_scene_diagnostic_and_rule_identities_and_input_hashes_verified",
                 "two_repetition_ABBA_and_all_return_hashes_verified"):
        require(canonical_review[flag] is True, "local independent claim " + flag)
    equal(file_hash(canonical_review["review_script"]), canonical_review["review_script_sha256"], "local reviewer script binding")
    verify_bytes(canonical_manifest["input_sha256"])
    equal(len(canonical_manifest["upstream_shard_sha256"]), 1170, "local comparator complete upstream shards")
    verify_bytes(canonical_manifest["upstream_shard_sha256"])
    metadata_refs = canonical_report["checkpoints"] + canonical_report["rule_checkpoints"]
    equal(len(metadata_refs), 585, "local metadata population")
    metadata_hashes = {ref["path"]: ref["sha256"] for ref in metadata_refs}
    equal(len(metadata_hashes), 585, "unique local metadata shards")
    equal(metadata_hashes, canonical_review["new_metadata_byte_hashes"], "local independently checked metadata")
    verify_bytes(metadata_hashes)
    equal([note["actual_timer"], note["actual_duration_unit"], note["historical_clock_remeasurements"]],
          ["time.perf_counter_ns", "integer nanoseconds", 0], "prior timer clarification")
    equal(note["source_sha256"], canonical_manifest["source_sha256"][note["source"]], "prior clarified source binding")
    parent, prior, prior_checked = [read(path) for path in PARENT_PATHS]
    parent_hash = manifest["input_sha256"][PARENT_PATHS[0]]
    equal(canonical_manifest["parent_manifest_sha256"], parent_hash, "same owned parent")
    equal(len(parent["source_sha256"]), 302, "original 302 algorithm sources")
    equal({path: manifest["source_sha256"][path] for path in parent["source_sha256"]},
          parent["source_sha256"], "original algorithm source bytes")
    equal(len(parent["input_sha256"]), 6, "six owned direct ancestor inputs")
    verify_bytes(parent["input_sha256"])
    equal([digest(row) for row in parent["records"]],
          [row["parent_record_sha256"] for row in canonical_manifest["records"]], "unchanged input declarations")
    counts, phases = declaration(parent)
    equal(counts, COUNTS, "independent population")
    equal(parent["counts"], counts, "parent population")
    equal(manifest["counts"], counts, "new population")
    equal([manifest["records_sha256"], manifest["rules_sha256"], manifest["phase_order_sha256"]],
          [digest(parent["records"]), digest(parent["rules"]), digest(phases)], "new frozen declarations")
    equal(manifest["resources"], RESOURCES, "resource predeclaration")
    equal(parent["resources"], RESOURCES, "original resources retained")
    equal([manifest["scope"], manifest["mode_plan"]], [SCOPE, MODE_PLAN], "fixed-order exploratory contract")
    expected_environment = {**parent["environment"], "wall_timer": "time.perf_counter_ns",
                            "algorithm_call_timer": "time.perf_counter"}
    equal(manifest["environment"], expected_environment, "corrected outer and retained inner clock labels")
    equal([manifest["formal_algorithm_calls_before_freeze"], manifest["oracle_searches"]], [0, 0], "freeze activity")
    clock_sources = audit_clock_sources()
    equal([prior["manifest_sha256"], prior["version"]], [parent_hash, parent["version"]], "prior owned report identity")
    checked_receipt(prior_checked, parent, parent_hash, manifest["input_sha256"][PARENT_PATHS[1]], prior["summary"])
    equal([comparison["schema_version"], comparison["version"], comparison["passed"], comparison["manifest_sha256"]],
          [1, VERSION, True, mh], "combined comparison identity")
    for field in ("source_sha256", "input_sha256", "counts", "mode_plan", "environment"):
        equal(comparison[field], manifest[field], "comparison contract " + field)
    equal(sorted(comparison["reports"]), list(sorted(MODES)), "two complete mode report refs")
    equal(sorted(comparison["checks"]), list(sorted(MODES)), "two complete mode check refs")
    receipts, results, costs_by_mode, intervals, evidence_hashes = {}, {}, {}, {}, {}
    for mode in MODES:
        equal(comparison["reports"][mode]["path"], REPORTS[mode], "declared mode report path")
        equal(comparison["checks"][mode]["path"], CHECKS[mode], "declared mode check path")
        receipt, checked = bound(comparison["reports"][mode]), bound(comparison["checks"][mode])
        rh = comparison["reports"][mode]["sha256"]
        receipts[mode] = receipt
        equal([receipt["schema_version"], receipt["version"], receipt["manifest_sha256"], receipt["mode"]],
              [1, VERSION, mh, mode], "mode receipt identity")
        for field in ("source_sha256", "input_sha256", "counts", "scope", "mode_plan", "environment", "resources"):
            equal(receipt[field], manifest[field], "mode contract " + field)
        equal(receipt["algorithm_calls"], {"production": 3900, "diagnostic": 7384, "rule": 12240, "oracle": 0},
              "same declared actual algorithm calls")
        intervals[mode] = utc_interval(receipt)
        costs = accounting(receipt["ledger"], phases, receipt["main_interval"])
        costs_by_mode[mode] = costs
        equal(sorted(receipt["outputs"]), ["paired_report", "saved_check"], "mode output references")
        paired_report, saved_check = bound(receipt["outputs"]["paired_report"]), bound(receipt["outputs"]["saved_check"])
        reviewed = inspect_paired_report(paired_report, prior, parent, parent_hash, costs, receipt["ledger"], mode)
        results[mode] = reviewed
        checked_receipt(saved_check, parent, parent_hash, receipt["outputs"]["paired_report"]["sha256"], reviewed["summary"])
        equal([checked["manifest_sha256"], checked["report_sha256"], checked["mode"]], [mh, rh, mode], "outer check bindings")
        for field in ("source_sha256", "counts", "environment", "resources"):
            equal(checked[field], manifest[field], "outer check " + field)
        for flag in ("passed", "exclusive_accounting_verified", "phase_counts_verified", "full_evidence_rechecked"):
            require(checked[flag] is True, "outer check flag " + flag)
        equal([checked[key] for key in ("wall_ns", "measured_ns", "unassigned_ns")],
              [costs[key] for key in ("wall_ns", "measured_ns", "unassigned_ns")], "outer check arithmetic")
        equal([checked["algorithm_reruns"], checked["oracle_searches"]], [0, 0], "outer checker nonexecution")
        evidence = bound(checked["evidence_check"])
        checked_receipt(evidence, parent, parent_hash, receipt["outputs"]["paired_report"]["sha256"], reviewed["summary"])
        evidence_hashes[mode] = checked["evidence_check"]
    require(intervals["legacy"][1] <= intervals["canonical"][0], "legacy finish precedes canonical start in recorded UTC")
    require(not (set(results["legacy"]["shard_byte_hashes"]) & set(results["canonical"]["shard_byte_hashes"])),
            "disjoint mode checkpoint paths")
    # Body equality was checked above for both modes against the same baseline.
    # This additional retained digest list is a portable compact census only.
    equal(results["legacy"]["scientific_hashes"], results["canonical"]["scientific_hashes"],
          "all non-time scientific records coincide between modes")
    summary = comparison_summary(receipts)
    equal(comparison["summary"], summary, "independently rebuilt complete workflow comparison")
    require(comparison["all_complete_mode_outputs_equal_except_call_timing"] is True, "comparison full output claim")
    equal([comparison["algorithm_reruns"], comparison["oracle_searches"]], [0, 0], "comparison nonexecution")
    for mapping in (manifest["source_sha256"], manifest["input_sha256"], canonical_manifest["input_sha256"],
                    canonical_manifest["upstream_shard_sha256"], metadata_hashes, parent["input_sha256"], REFERENCES):
        verify_bytes(mapping)
    equal([file_hash(MANIFEST), file_hash(COMPARISON), file_hash(script)],
          [mh, comparison_hash, script_hash], "final review source/input bytes")
    result = {"schema_version": 1, "version": "quaternary-workflow-compare-independent-review-v1",
        "passed": True, "created_at_utc": datetime.now(timezone.utc).isoformat(),
        "review_script": script, "review_script_sha256": script_hash,
        "manifest_sha256": mh, "comparison_sha256": comparison_hash,
        "reports": comparison["reports"], "checks": comparison["checks"], "evidence_checks": evidence_hashes,
        "source_count": 315, "preserved_source_count": 312, "input_count": 8,
        "all_frozen_sources_and_direct_input_bytes_verified": True,
        "owned_six_direct_ancestor_inputs_byte_hashes_verified": True,
        "inherited_local_metadata_shards_byte_checked": 585, "inherited_upstream_shards_byte_checked": 1170,
        "counts_per_mode": counts, "mode_plan": MODE_PLAN, "environment": expected_environment,
        "mode_UTC_recorded_order_verified": True,
        "complete_phase_sequences_and_main_boundaries_verified": True,
        "exclusive_nanosecond_arithmetic_verified": True,
        "all_individual_inner_seconds_contained_in_corresponding_outer_ns_phase": True,
        "two_repetition_ABBA_and_all_return_hashes_verified": True,
        "new_paired_return_fingerprints_checked": 22568,
        "new_rule_return_fingerprints_checked": 24480,
        "historical_paired_return_fingerprints_unique": 11284,
        "new_drawing_shards_checked": 1074, "new_rule_shards_checked": 96,
        "both_mode_complete_outputs_compared_to_same_previous_owned_bodies": True,
        "all_non_time_scientific_fields_equal_between_modes": True,
        "direct_copy_arithmetic_verified": True,
        "clock_source_static_declarations": clock_sources,
        "summary": summary, "costs": costs_by_mode,
        "mode_paired_summaries": {mode: results[mode]["summary"] for mode in MODES},
        "new_shard_byte_hashes": {mode: results[mode]["shard_byte_hashes"] for mode in MODES},
        "all_unique_referenced_files_checked": len(REFERENCES),
        "project_module_imports": 0, "new_comparator_runs": 0, "algorithm_runs": 0,
        "oracle_searches": 0, "historical_clock_remeasurements": 0,
        "scope": "Independent stdlib source/input byte, complete body, input identity, stored return hash, "
            "AB/BA order, phase sequence, inner-seconds containment and outer-nanosecond arithmetic audit. "
            "Both modes compare full non-time bodies against the same old owned archive; repeated actual "
            "returns retain hashes and one full new body per input, not four separately saved return bodies. "
            "Two old checker receipts per mode are bound without importing or running that checker. "
            "Canonical ancestor metadata and upstream shards are byte-bound, not retimed or fully reaudited. "
            "No original oracle re-audit, historical clock authentication, repeated balanced-order estimate, "
            "universal speed guarantee, new completeness or extendibility proof."}
    with location(DESTINATION).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, ensure_ascii=False, indent=2, allow_nan=False)
        stream.write("\n")
    print(json.dumps({"passed": True, "output": DESTINATION, "summary": summary},
                     ensure_ascii=False, indent=2), flush=True)


class SyntheticChecks(unittest.TestCase):
    """Exercise independent audit rejection boundaries without any real inputs."""

    def setUp(self):
        """Use a four-phase timeline whose main interval includes two phases."""
        self.phases = ["entry_binding", "archive_context", "summary", "paired_report_write"]
        self.records = [{"stage": name, "start_ns": 10 * i, "end_ns": 10 * i + 5, "ok": True}
                        for i, name in enumerate(self.phases)]
        self.ledger = {"wall_ns": 40, "records": self.records,
                       "stages": {name: {"count": 1, "elapsed_ns": 5, "failed": 0} for name in self.phases},
                       "measured_ns": 20, "unassigned_ns": 20}
        self.main = {"start_ns": 8, "end_ns": 28}

    def test_complete_timing_arithmetic(self):
        """Rebuild exclusive outer/main totals, including unassigned intervals."""
        result = accounting(self.ledger, self.phases, self.main)
        self.assertEqual(result["wall_ns"], 40)
        self.assertEqual(result["main_measured_ns"], 10)
        self.assertEqual(result["main_unassigned_ns"], 10)

    def test_interval_overlap_and_false_int(self):
        """Overlaps and bool nanoseconds cannot pass Python's int subclassing."""
        self.records[1]["start_ns"] = 4
        with self.assertRaises(AssertionError):
            accounting(self.ledger, self.phases, self.main)
        self.records[1]["start_ns"] = True
        with self.assertRaises(AssertionError):
            accounting(self.ledger, self.phases, self.main)

    def test_order_and_failed_phase(self):
        """Correct totals cannot conceal phase reordering or failure."""
        with self.assertRaises(AssertionError):
            accounting(self.ledger, list(reversed(self.phases)), self.main)
        self.records[2]["ok"] = False
        with self.assertRaises(AssertionError):
            accounting(self.ledger, self.phases, self.main)

    def test_wrong_main_boundary_and_totals(self):
        """Main interval boundaries and stage aggregation are independently bound."""
        with self.assertRaises(AssertionError):
            accounting(self.ledger, self.phases, {"start_ns": 0, "end_ns": 28})
        self.ledger["measured_ns"] += 1
        with self.assertRaises(AssertionError):
            accounting(self.ledger, self.phases, self.main)

    def test_strict_full_json(self):
        """Numerically equal scalar types and nonfinite values remain distinct."""
        for first, second in ((True, 1), (False, 0), (1, 1.0), (-0.0, 0.0)):
            with self.assertRaises(AssertionError):
                equal({"trace": [first]}, {"trace": [second]}, "strict scalar type")
        with self.assertRaises(ValueError):
            encoded({"value": float("nan")})

    def test_nonportable_path(self):
        """Receipts must not accept private paths or path traversal."""
        for path in ("../escape", "C:/private/file", "outputs\\wrong.json"):
            with self.assertRaises(AssertionError):
                location(path)

    def test_abba_hash_and_containment(self):
        """Retained inner seconds must fit each corresponding outer ns phase."""
        fingerprint = "a" * 64
        rows = [{"repeat": r, "order": ["old", "new"] if r == 0 else ["new", "old"],
                 "old_seconds": 0.000000001, "new_seconds": 0.000000001,
                 "old_sha256": fingerprint, "new_sha256": fingerprint} for r in range(2)]
        outer = [{"stage": "production_" + name, "start_ns": i * 10, "end_ns": i * 10 + 2}
                 for i, name in enumerate(("old", "owned", "owned", "old"))]
        clocks(rows, fingerprint, 0, "production", iter(outer))
        rows[1]["new_sha256"] = "b" * 64
        with self.assertRaises(AssertionError):
            clocks(rows, fingerprint, 0, "production", iter(outer))
        rows[1]["new_sha256"] = fingerprint
        rows[1]["old_seconds"] = 0.01
        with self.assertRaises(AssertionError):
            clocks(rows, fingerprint, 0, "production", iter(outer))

    def test_copy_arithmetic(self):
        """Count saved closure rounds independently of producer copy counters."""
        outcome = {"triangle_saturation": {"rounds": [{}, {}, {}]}}
        self.assertEqual(copies(outcome, False), dict(zip(FIELDS, (1, 3, 9, 6, 3))))
        self.assertEqual(copies({"run": {"phases": [{"outcome": outcome}]}}, True), copies(outcome, False))

    def test_utc_ordering(self):
        """Offset, reversal and noncanonical UTC metadata are rejected."""
        good = {"started_at_utc": "2026-10-04T08:00:00+00:00", "finished_at_utc": "2026-10-04T08:01:00+00:00"}
        utc_interval(good)
        with self.assertRaises(AssertionError):
            utc_interval({**good, "finished_at_utc": "2026-10-04T07:59:00+00:00"})
        with self.assertRaises(AssertionError):
            utc_interval({key: value.replace("+00:00", "+01:00") for key, value in good.items()})

    def test_comparison_denominators(self):
        """Compute a 25 percent change using each same-scope legacy denominator."""
        rows = {}
        for mode, multiplier in (("legacy", 4), ("canonical", 3)):
            rows[mode] = {"main_interval": {"start_ns": 0, "end_ns": 10 * multiplier},
                          "ledger": {"wall_ns": 20 * multiplier, "unassigned_ns": multiplier,
                                     "stages": {key: {"elapsed_ns": multiplier} for key in
                                                ("paired_expected_hash", "paired_compare_hash", "saved_check")}}}
        result = comparison_summary(rows)
        for value in result.values():
            self.assertEqual(value["canonical_over_legacy"], 0.75)
            self.assertEqual(value["reduction_fraction"], 0.25)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="synthetic audit tests only; no saved inputs")
    options = parser.parse_args()
    if options.self_test:
        unittest.main(argv=[__file__], exit=True)
    else:
        main()

