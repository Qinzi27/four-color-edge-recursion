"""Independently inspect saved workflow timing and complete owned evidence.

Only Python's standard library is used. This script imports no project module,
does not run algorithms or an oracle, and does not remeasure historical clocks.
It compares every saved result against the previous owned run, reconstructs
declarations and arithmetic, and writes its receipt with exclusive creation.
"""

from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
from pathlib import Path
from statistics import median
import gzip
import json
import re


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "outputs/quaternary-workflow-cost-"
MANIFEST = PREFIX + "manifest-2026-10-04.json.gz"
REPORT = PREFIX + "2026-10-04.json.gz"
CHECK = PREFIX + "check-2026-10-04.json"
DESTINATION = PREFIX + "independent-review-2026-10-04.json"
PARENT = "outputs/quaternary-triangle-saturation-owned-"
PARENT_PATHS = (PARENT + "manifest-2026-10-03.json.gz", PARENT + "2026-10-03.json.gz",
                PARENT + "check-2026-10-03.json")
FIELDS = ("closure_calls", "outer_rounds", "old_direct_deepcopies",
          "new_direct_deepcopies", "eliminated_direct_deepcopies")
REFERENCES = {}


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


def main():
    """Inspect all saved evidence, then exclusively publish a review receipt."""
    require(not location(DESTINATION).exists(), "independent review already exists")
    manifest, receipt, checked = read(MANIFEST), read(REPORT), read(CHECK)
    manifest_hash, report_hash, check_hash = file_hash(MANIFEST), file_hash(REPORT), file_hash(CHECK)
    require(len(manifest["source_sha256"]) == 307, "307 frozen sources")
    equal(sorted(manifest["input_sha256"]), sorted(PARENT_PATHS), "three direct parent inputs")
    verify_bytes(manifest["source_sha256"])
    verify_bytes(manifest["input_sha256"])
    parent, prior, prior_checked = [read(name) for name in PARENT_PATHS]
    parent_hash = manifest["input_sha256"][PARENT_PATHS[0]]
    require(len(parent["source_sha256"]) == 302, "302 preserved source files")
    equal({name: manifest["source_sha256"][name] for name in parent["source_sha256"]},
          parent["source_sha256"], "entire parent source freeze retained")
    equal(sorted(set(manifest["source_sha256"]) - set(parent["source_sha256"])), sorted((
        "scripts/quaternary_stage_timer.py", "tests/test_quaternary_stage_timer.py",
        "scripts/validate_quaternary_workflow_cost.py", "tests/test_validate_quaternary_workflow_cost.py",
        "docs/QUATERNARY_WORKFLOW_COST_PROTOCOL-2026-10-04.md")), "five measurement sources")
    verify_bytes(parent["input_sha256"])
    counts, phases = declaration(parent)
    equal(counts, {"drawings": 537, "eligibility": {"geometry_error": 12, "ready": 488,
          "geometry_audit_error": 37}, "scenes": 975, "diagnostics": 1846, "rule_cases": 6120}, "expected census")
    equal(parent["counts"], counts, "parent census")
    equal([manifest["schema_version"], manifest["version"]], [1, "quaternary-workflow-cost-v1"], "manifest version")
    equal([manifest["records_sha256"], manifest["rules_sha256"], manifest["phase_order_sha256"]],
          [digest(parent["records"]), digest(parent["rules"]), digest(phases)], "frozen declarations")
    equal(manifest["resources"], {"workers": 1, "paired_repetitions": 2, "decision_limit": 128,
          "probe_limit": 8192, "oracle_searches": 0, "rule_batch_size": 128, "rule_calls_per_version": 1,
          "warmup_calls": 0, "work_log": False, "profiling": False}, "resource declaration")
    equal(manifest["resources"], parent["resources"], "unchanged resources")
    equal(manifest["environment"], parent["environment"], "unchanged environment")
    equal([manifest["formal_algorithm_calls_before_freeze"], manifest["oracle_searches"]], [0, 0], "freeze activity")
    equal([receipt["schema_version"], receipt["version"], receipt["manifest_sha256"]],
          [1, manifest["version"], manifest_hash], "receipt binding")
    for field in ("source_sha256", "input_sha256", "counts", "scope"):
        equal(receipt[field], manifest[field], "receipt " + field)
    equal(manifest["counts"], counts, "measurement census")
    equal(receipt["algorithm_calls"], {"production": 3900, "diagnostic": 7384, "rule": 12240, "oracle": 0},
          "formal call count declaration")
    costs = accounting(receipt["ledger"], phases, receipt["main_interval"])
    equal(sorted(receipt["outputs"]), ["paired_report", "saved_check"], "output references")
    report = bound(receipt["outputs"]["paired_report"])
    saved_check = bound(receipt["outputs"]["saved_check"])
    equal([report["schema_version"], report["version"], report["manifest_sha256"]],
          [1, parent["version"], parent_hash], "owned-compatible evidence header")
    equal([prior["manifest_sha256"], prior["version"]], [parent_hash, parent["version"]], "old owned report binding")
    new_refs = report["checkpoints"] + report["rule_checkpoints"]
    old_refs = prior["checkpoints"] + prior["rule_checkpoints"]
    equal([len(report["checkpoints"]), len(report["rule_checkpoints"]),
           len(prior["checkpoints"]), len(prior["rule_checkpoints"])], [537, 48, 537, 48], "shard coverage")
    require(len({ref["path"] for ref in new_refs}) == 585, "unique new shards")
    require(not ({ref["path"] for ref in new_refs} & {ref["path"] for ref in old_refs}), "new and old shards disjoint")
    call_names = {"production_old", "production_owned", "diagnostic_old", "diagnostic_owned"}
    call_intervals = iter(r for r in receipt["ledger"]["records"] if r["stage"] in call_names)
    production, diagnostics, rule_totals, statuses = [], [], dict.fromkeys(FIELDS, 0), Counter()
    per_drawing = []
    for i, (record, new_ref, old_ref) in enumerate(zip(parent["records"], report["checkpoints"], prior["checkpoints"])):
        current, old = bound(new_ref), bound(old_ref)
        for shard in (current, old):
            equal(sorted(shard), ["manifest_sha256", "record_sha256", "result"], "drawing shard fields")
            equal([shard["manifest_sha256"], shard["record_sha256"]], [parent_hash, digest(record)], "drawing bindings")
            equal(sorted(shard["result"]), ["key", "runs"], "drawing result fields")
            equal(shard["result"]["key"], record["key"], "drawing key")
            equal([run["scenario"] for run in shard["result"]["runs"]],
                  [scene["id"] for scene in record["scenes"]], "complete scene order")
        diagnostic_count = 0
        for j, (run, prior_run, scene) in enumerate(zip(current["result"]["runs"], old["result"]["runs"], record["scenes"])):
            fields = ("scenario", "result", "timings", "copy_counts", "diagnostics")
            equal(sorted(run), sorted(fields), "production row fields")
            equal(sorted(prior_run), sorted(fields), "parent production row fields")
            equal({k: run[k] for k in ("scenario", "result", "copy_counts")},
                  {k: prior_run[k] for k in ("scenario", "result", "copy_counts")}, "complete production output equality")
            equal(digest(run["result"]), scene["envelope_sha256"], "production envelope hash")
            equal(digest(run["result"]["original_input"]), scene["raw_sha256"], "production literal input")
            equal(run["copy_counts"], copies(run["result"], True), "production direct-copy counts")
            clocks(run["timings"], digest(run["result"]), i + j, "production", call_intervals)
            clocks(prior_run["timings"], digest(run["result"]), i + j, "production", None, consume=False)
            production.append({k: run[k] for k in ("timings", "copy_counts")})
            expected_count = record["diagnostic_counts"].get(scene["id"], 0)
            equal([len(run["diagnostics"]), len(prior_run["diagnostics"])], [expected_count] * 2, "conditional coverage")
            for k, (item, previous) in enumerate(zip(run["diagnostics"], prior_run["diagnostics"])):
                equal(sorted(item), sorted(("index", "input_sha256", "outcome", "timings", "copy_counts")), "diagnostic fields")
                equal(sorted(previous), sorted(item), "parent diagnostic fields")
                equal({key: value for key, value in item.items() if key != "timings"},
                      {key: value for key, value in previous.items() if key != "timings"}, "complete conditional output equality")
                equal([item["index"], item["input_sha256"]], [k, digest(item["outcome"]["original_input"])], "conditional input binding")
                equal(item["copy_counts"], copies(item["outcome"], False), "conditional direct-copy counts")
                clocks(item["timings"], digest(item["outcome"]), i + j + k, "diagnostic", call_intervals)
                clocks(previous["timings"], digest(item["outcome"]), i + j + k, "diagnostic", None, consume=False)
                diagnostics.append({key: item[key] for key in ("timings", "copy_counts")})
                diagnostic_count += 1
        per_drawing.append({"key": record["key"], "scenes": len(record["scenes"]), "diagnostics": diagnostic_count,
                            "old_sha256": old_ref["sha256"], "new_sha256": new_ref["sha256"]})
        if (i + 1) % 100 == 0:
            print(json.dumps({"independently_compared_drawings": i + 1}), flush=True)
    require(next(call_intervals, None) is None, "every paired phase has a matching inner clock")
    rule_count = 0
    for i, (new_ref, old_ref) in enumerate(zip(report["rule_checkpoints"], prior["rule_checkpoints"])):
        current, old = bound(new_ref), bound(old_ref)
        equal(current, old, "complete rule shard equality to previous owned run")
        equal(sorted(current), ["input_sha256", "manifest_sha256", "rows"], "rule shard fields")
        batch = parent["rules"][i * 128:(i + 1) * 128]
        equal([current["manifest_sha256"], current["input_sha256"]], [parent_hash, digest(batch)], "rule shard bindings")
        equal(len(current["rows"]), len(batch), "rule batch count")
        for case, item in zip(batch, current["rows"]):
            equal(sorted(item), sorted(("id", "input_sha256", "source_case_sha256", "baseline", "outcome",
                                        "baseline_sha256", "outcome_sha256", "copy_counts")), "rule row fields")
            equal([item["id"], item["input_sha256"], item["source_case_sha256"]],
                  [case["id"], digest(case["document"]), case["source_case_sha256"]], "rule identities")
            equal(item["baseline"], item["outcome"], "complete old/owned rule equality")
            for field in ("baseline", "outcome"):
                equal(item[field]["original_input"], case["document"], "full literal rule premises")
                equal(item[field + "_sha256"], digest(item[field]), "full rule output fingerprint")
            equal(item["copy_counts"], copies(item["outcome"], False), "rule direct-copy counts")
            for field in FIELDS:
                rule_totals[field] += item["copy_counts"][field]
            statuses[item["outcome"]["status"]] += 1
            rule_count += 1
    equal([len(production), len(diagnostics), rule_count], [975, 1846, 6120], "saved complete result census")
    summary = {"production": group_summary(production), "diagnostics": group_summary(diagnostics),
               "rules": {"cases": rule_count, "copy_counts": rule_totals, "status_counts": dict(statuses)}}
    equal(report["summary"], summary, "independently reconstructed full paired summary")
    execution = report["execution"]
    equal([execution["workers"], execution["resumed_drawings"], execution["resumed_rule_batches"],
           execution["new_oracle_searches"], execution["environment"]], [1, 0, 0, 0, manifest["environment"]],
          "fresh sequential execution conditions")
    equal(execution["wall_seconds"], costs["main_seconds"], "main interval clock binding")
    equal(execution["timing_scope"], "prefilter versus owned calls only; no profiling or work_log; "
          "rule regression comparisons untimed; copy counts derived outside timers", "legacy inner timing scope")
    checked_receipt(saved_check, parent, parent_hash, receipt["outputs"]["paired_report"]["sha256"], summary)
    checked_receipt(prior_checked, parent, parent_hash, manifest["input_sha256"][PARENT_PATHS[1]], prior["summary"])
    equal([checked["manifest_sha256"], checked["report_sha256"]], [manifest_hash, report_hash], "cost check binding")
    equal(checked["source_sha256"], manifest["source_sha256"], "cost check sources")
    equal(checked["counts"], counts, "cost check counts")
    for flag in ("passed", "exclusive_accounting_verified", "phase_counts_verified", "full_evidence_rechecked"):
        require(checked[flag] is True, "cost check flag " + flag)
    equal([checked[k] for k in ("wall_ns", "measured_ns", "unassigned_ns")],
          [costs[k] for k in ("wall_ns", "measured_ns", "unassigned_ns")], "cost check arithmetic")
    equal([checked["algorithm_reruns"], checked["oracle_searches"]], [0, 0], "cost check nonexecution")
    checked_receipt(bound(checked["evidence_check"]), parent, parent_hash,
                    receipt["outputs"]["paired_report"]["sha256"], summary)
    verify_bytes(manifest["source_sha256"])
    verify_bytes(manifest["input_sha256"])
    verify_bytes(parent["input_sha256"])
    equal([file_hash(MANIFEST), file_hash(REPORT), file_hash(CHECK)],
          [manifest_hash, report_hash, check_hash], "measurement receipt final bytes")
    inner_seconds = sum(r[name + "_seconds"] for kind in ("production", "diagnostics")
                        for r in summary[kind]["paired_repetitions"] for name in ("old", "new"))
    result = {"schema_version": 1, "version": "quaternary-workflow-cost-independent-saved-review-v1",
        "passed": True, "created_at_utc": datetime.now(timezone.utc).isoformat(),
        "review_script": Path(__file__).relative_to(ROOT).as_posix(),
        "review_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "manifest_sha256": manifest_hash, "report_sha256": report_hash, "check_sha256": check_hash,
        "source_count": 307, "preserved_source_count": 302, "input_count": 3,
        "all_frozen_source_and_direct_input_bytes_unchanged": True,
        "inherited_six_direct_inputs_byte_hashes_verified": True,
        "counts": counts, "phase_order_sha256": digest(phases),
        "complete_phase_sequence_and_main_boundaries_verified": True,
        "exclusive_nanosecond_arithmetic_verified": True,
        "all_individual_inner_call_timers_contained_in_corresponding_outer_phase": True,
        "new_drawing_shards_checked": 537, "new_rule_shards_checked": 48,
        "all_585_new_shards_compared_to_previous_owned_full_outputs": True,
        "new_shard_byte_hashes": {r["path"]: r["sha256"] for r in new_refs},
        "all_unique_referenced_files_checked": len(REFERENCES),
        "new_paired_call_fingerprints_checked": 11284, "old_paired_call_fingerprints_checked": 11284,
        "two_repetition_ABBA_orders_verified": True, "direct_copy_arithmetic_verified": True,
        "summary": summary, "costs": costs, "paired_inner_seconds": inner_seconds,
        "main_wall_minus_paired_inner_seconds": costs["main_seconds"] - inner_seconds,
        "per_drawing": per_drawing, "project_module_imports": 0, "algorithm_runs": 0,
        "oracle_searches": 0, "historical_clock_remeasurements": 0,
        "scope": "Independent stdlib byte, full-output, declaration, sequence and recorded arithmetic review. "
        "Every new complete result is compared to the corresponding prior owned saved result. "
        "Repeated timed calls retain hashes, not a separately saved full output for every repetition. "
        "Phase times include the documented opaque reading/comparison functions and measurement scheduling. "
        "No historical clock remeasurement, original oracle re-audit, algorithm execution, inferred pure-I/O "
        "decomposition, general speed guarantee, new mathematical completeness or reachability proof."}
    with location(DESTINATION).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, ensure_ascii=False, indent=2, allow_nan=False)
        stream.write("\n")
    print(json.dumps({"passed": True, "review": DESTINATION, "costs": costs,
                      "paired_inner_seconds": inner_seconds}, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
