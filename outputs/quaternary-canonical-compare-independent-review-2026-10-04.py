"""Independently verify saved canonical-comparison evidence using only stdlib.

This review never imports project modules, compares through the new comparator,
invokes an algorithm/oracle, or reconstructs historical clock readings. The new
metadata retains references to two complete saved inputs, not four historical
algorithm returns. Run --self-test for synthetic checks only; no archive is read.
"""

from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
from pathlib import Path
from statistics import median
import argparse
import ast
import gzip
import json
import unittest


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "outputs/quaternary-canonical-compare-"
MANIFEST = PREFIX + "manifest-2026-10-04.json.gz"
REPORT = PREFIX + "2026-10-04.json.gz"
CHECK = PREFIX + "check-2026-10-04.json"
DESTINATION = PREFIX + "independent-review-2026-10-04.json"
VERSION = "quaternary-canonical-compare-experiment-v1"
COST_PREFIX = "outputs/quaternary-workflow-cost-"
COST_PATHS = tuple(COST_PREFIX + suffix for suffix in (
    "manifest-2026-10-04.json.gz", "2026-10-04.json.gz", "check-2026-10-04.json",
    "independent-review-2026-10-04.json"))
OWNED_PREFIX = "outputs/quaternary-triangle-saturation-owned-"
OWNED_PATHS = tuple(OWNED_PREFIX + suffix for suffix in (
    "manifest-2026-10-03.json.gz", "2026-10-03.json.gz", "check-2026-10-03.json"))
PARENT_HASHES = dict(zip(COST_PATHS + OWNED_PATHS, (
    "d901fa5e5eb68e9ad9ead94cbd3877b1eb625912b014213435b4601d682a4cbe",
    "dab4d2cb375d6c006527ad605acbc1ddd34fe109e40c1355072e31f14b154cad",
    "ea3bae483c27a92010ea4dbed46e6a817cd5a116e4a3fc9a700cda9932e14b41",
    "8be96c763f3a592991d84d97997d7be709077202af73f8e48f04ce959d8d9049",
    "74f4a763b394bc8671b97187e8e95086f4004978c50a34cecc8a056a2ab0d25e",
    "8d760e95a67d295bd61e7e1ae1a915ddf14c5d4087a3936c6dd0c7258df0fcd3",
    "6c7841c013a7c6b11fb4f608383d10166024a4d5958d09e912048af2ce244aa2")))
RESOURCES = {"workers": 1, "repetitions": 2, "comparisons_per_group": 4,
             "rule_comparisons": 1, "rule_batch_size": 128, "warmup_calls": 0,
             "algorithm_runs": 0, "oracle_searches": 0}
COUNTS = {"drawings": 537, "eligibility": {"geometry_error": 12, "ready": 488,
          "geometry_audit_error": 37}, "scenes": 975, "diagnostics": 1846, "rule_cases": 6120}
REFERENCES = {}


def require(condition, message):
    """Keep all checks active even when Python runs with optimization enabled."""
    if not condition:
        raise AssertionError(message)


def encoded(value):
    """Encode the full JSON tree with the old portable format, without coercion."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def equal(actual, expected, label):
    """Compare complete canonical bytes; digest equality alone is insufficient."""
    require(encoded(actual) == encoded(expected), label)


def digest(value):
    """Compute the published SHA-256 from complete old-format JSON bytes."""
    return sha256(encoded(value)).hexdigest()


def fields(value, names, label):
    """Reject both omitted and unexpected metadata fields."""
    require(type(value) is dict, label + " must be a dict")
    equal(sorted(value), sorted(names), label + " fields")


def location(name):
    """Resolve only portable repository-relative paths without traversal."""
    require(type(name) is str, "path must be a string")
    path = Path(name)
    require(not path.is_absolute() and ".." not in path.parts and ":" not in name
            and "\\" not in name, "nonportable artifact path")
    return ROOT / path


def file_hash(name):
    """Stream physical bytes independently of project read/hash helpers."""
    result = sha256()
    with location(name).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()


def read(name):
    """Load an existing JSON/gzip artifact without changing it."""
    opener = gzip.open if name.endswith(".gz") else open
    with opener(location(name), "rt", encoding="utf-8") as stream:
        return json.load(stream)


def verify_bytes(mapping):
    """Check every frozen source/input/hash at the review boundaries."""
    for name, fingerprint in mapping.items():
        equal(file_hash(name), fingerprint, "frozen bytes: " + name)


def bound(ref):
    """Hash each referenced physical file before parsing its complete body."""
    fields(ref, ("path", "sha256"), "reference")
    name, fingerprint = ref["path"], ref["sha256"]
    equal(file_hash(name), fingerprint, "reference bytes: " + name)
    if name in REFERENCES:
        equal(REFERENCES[name], fingerprint, "reference drift")
    REFERENCES[name] = fingerprint
    return read(name)


def embedded_refs(value):
    """Enumerate explicit path/hash pairs in parent declarations and receipts."""
    if type(value) is dict:
        if set(value) == {"path", "sha256"}:
            yield value
        else:
            for child in value.values():
                yield from embedded_refs(child)
    elif type(value) is list:
        for child in value:
            yield from embedded_refs(child)


def census(parent):
    """Recount the frozen finite population, independent of summary claims."""
    return {"drawings": len(parent["records"]),
            "eligibility": dict(Counter(r["eligibility"] for r in parent["records"])),
            "scenes": sum(len(r["scenes"]) for r in parent["records"]),
            "diagnostics": sum(sum(r["diagnostic_counts"].values()) for r in parent["records"]),
            "rule_cases": len(parent["rules"])}


def ancestry(manifest):
    """Bind the seven exact completed parents and their referenced physical files."""
    equal(manifest["input_sha256"], PARENT_HASHES, "seven predeclared parent hashes")
    verify_bytes(PARENT_HASHES)
    cost, cost_report, cost_check, independent, parent, prior, prior_check = [
        read(name) for name in COST_PATHS + OWNED_PATHS]
    equal([len(manifest["source_sha256"]), len(cost["source_sha256"]), len(parent["source_sha256"])],
          [312, 307, 302], "frozen source counts")
    for ancestor in (cost, parent):
        equal({name: manifest["source_sha256"][name] for name in ancestor["source_sha256"]},
              ancestor["source_sha256"], "all ancestor source bytes preserved")
    equal(cost["input_sha256"], {name: PARENT_HASHES[name] for name in OWNED_PATHS}, "cost parents")
    require(len(parent["input_sha256"]) == 6, "owned six direct ancestor inputs")
    verify_bytes(parent["input_sha256"])
    equal([cost["records_sha256"], cost["rules_sha256"], parent["rules_sha256"]],
          [digest(parent["records"]), digest(parent["rules"]), digest(parent["rules"])], "inherited declarations")
    equal(census(parent), COUNTS, "independent finite census")
    for item in (manifest, cost, cost_report, cost_check, independent, parent, prior_check):
        equal(item["counts"], COUNTS, "parent population")
    ch, ph = PARENT_HASHES[COST_PATHS[0]], PARENT_HASHES[OWNED_PATHS[0]]
    equal([cost_report["manifest_sha256"], cost_check["manifest_sha256"], independent["manifest_sha256"]],
          [ch] * 3, "cost manifest binding")
    equal([cost_check["report_sha256"], independent["report_sha256"]],
          [PARENT_HASHES[COST_PATHS[1]]] * 2, "cost report binding")
    equal(independent["check_sha256"], PARENT_HASHES[COST_PATHS[2]], "cost independent check")
    equal(file_hash(independent["review_script"]), independent["review_script_sha256"], "cost review source")
    equal([prior["manifest_sha256"], prior_check["manifest_sha256"], manifest["parent_manifest_sha256"]],
          [ph] * 3, "owned manifest binding")
    equal(prior_check["report_sha256"], PARENT_HASHES[OWNED_PATHS[1]], "owned report binding")
    equal(prior_check["summary"], prior["summary"], "owned saved summary")
    for item in (cost_check, independent, prior_check):
        require(item["passed"] is True, "parent check not successful")
    for name in ("exclusive_accounting_verified", "phase_counts_verified", "full_evidence_rechecked"):
        require(cost_check[name] is True, "cost check flag " + name)
    require(independent["all_585_new_shards_compared_to_previous_owned_full_outputs"] is True,
            "cost complete-output review")
    equal([cost_report["source_sha256"], cost_check["source_sha256"]], [cost["source_sha256"]] * 2,
          "cost source receipts")
    equal(prior_check["source_sha256"], parent["source_sha256"], "owned source receipt")
    actual = bound(cost_report["outputs"]["paired_report"])
    equal(actual["manifest_sha256"], ph, "actual paired parent")
    for ref in (cost_report["outputs"]["saved_check"], cost_check["evidence_check"]):
        checked = bound(ref)
        require(checked["passed"] is True, "cost paired saved check")
        equal([checked["manifest_sha256"], checked["report_sha256"], checked["source_sha256"],
               checked["counts"], checked["summary"]],
              [ph, cost_report["outputs"]["paired_report"]["sha256"], parent["source_sha256"],
               COUNTS, actual["summary"]], "paired saved bindings")
    # Verify every explicit reference embedded in these parent artifacts, including
    # older source context. Their algorithm outputs need not be regenerated here.
    extra = {}
    for item in (cost, cost_report, cost_check, independent, parent, prior, prior_check, actual):
        for ref in embedded_refs(item):
            if ref["path"] in extra:
                equal(extra[ref["path"]], ref["sha256"], "consistent embedded reference")
            extra[ref["path"]] = ref["sha256"]
    verify_bytes(extra)
    upstream = {}
    for item in (prior, actual):
        equal([len(item["checkpoints"]), len(item["rule_checkpoints"])], [537, 48], "parent shard census")
        refs = item["checkpoints"] + item["rule_checkpoints"]
        require(len({ref["path"] for ref in refs}) == 585, "unique parent references")
        for ref in refs:
            require(ref["path"] not in upstream, "distinct saved input families")
            upstream[ref["path"]] = ref["sha256"]
    equal(manifest["upstream_shard_sha256"], upstream, "1170 complete saved-input references")
    verify_bytes(upstream)
    records = []
    for i, row in enumerate(parent["records"]):
        records.append({"key": row["key"], "eligibility": row["eligibility"],
                        "parent_record_sha256": digest(row), "scenes": row["scenes"],
                        "diagnostic_counts": row["diagnostic_counts"],
                        "expected_reference": prior["checkpoints"][i], "actual_reference": actual["checkpoints"][i]})
    batches = []
    for i, offset in enumerate(range(0, len(parent["rules"]), 128)):
        cases = parent["rules"][offset:offset + 128]
        batches.append({"offset": offset, "cases_sha256": digest(cases),
                        "cases": [{k: case[k] for k in ("id", "input_sha256", "source_case_sha256")} for case in cases],
                        "expected_reference": prior["rule_checkpoints"][i],
                        "actual_reference": actual["rule_checkpoints"][i]})
    equal([manifest["records"], manifest["rules"]], [records, batches], "complete ordered input declaration")
    return parent, extra


def old_timing(rows, fingerprint, parity):
    """Retain every historical hash and AB/BA label without remeasuring clocks."""
    equal(len(rows), 2, "historical timing repetitions")
    for repeat, row in enumerate(rows):
        fields(row, ("repeat", "order", "old_seconds", "new_seconds", "old_sha256", "new_sha256"), "old clock")
        order = ["old", "new"] if (repeat + parity) % 2 == 0 else ["new", "old"]
        equal([row["repeat"], row["order"]], [repeat, order], "historical AB/BA")
        for name in ("old", "new"):
            seconds = row[name + "_seconds"]
            require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "historical seconds")
            equal(row[name + "_sha256"], fingerprint, "historical complete-return fingerprint")


def new_timing(rows, fingerprint, parity):
    """Validate integer group durations and all 16 recorded comparison returns."""
    equal(len(rows), 2, "new timing repetitions")
    for repeat, row in enumerate(rows):
        fields(row, ("repeat", "order", "legacy_ns", "canonical_ns", "legacy_hashes", "canonical_hashes"), "new clock")
        order = ["legacy", "canonical"] if (repeat + parity) % 2 == 0 else ["canonical", "legacy"]
        equal([row["repeat"], row["order"]], [repeat, order], "new balanced AB/BA")
        for name in ("legacy", "canonical"):
            require(type(row[name + "_ns"]) is int and row[name + "_ns"] >= 0, "integer group duration")
            equal(row[name + "_hashes"], [fingerprint] * 4, "four full-comparison return hashes")


def inspect_pair(record, identity, expected, actual, fingerprint, parity):
    """Check all fields and full bodies, then saved timing metadata for one input."""
    fields(record, (*identity, "output_sha256", "timings"), "saved comparison row")
    equal({key: record[key] for key in identity}, identity, "comparison identity")
    equal(actual, expected, "complete owned versus cost JSON body")
    equal([digest(expected), digest(actual), record["output_sha256"]], [fingerprint] * 3, "complete saved hashes")
    equal([digest(expected["original_input"]), digest(actual["original_input"])],
          [identity["input_sha256"]] * 2, "literal original input hashes")
    new_timing(record["timings"], fingerprint, parity)


def inspect_drawing(manifest, row, saved, number):
    """Compare production and every conditional result in the declared order."""
    expected, actual = [bound(row[name]) for name in ("expected_reference", "actual_reference")]
    for body in (expected, actual):
        fields(body, ("manifest_sha256", "record_sha256", "result"), "parent drawing envelope")
        equal([body["manifest_sha256"], body["record_sha256"]],
              [manifest["parent_manifest_sha256"], row["parent_record_sha256"]], "parent drawing binding")
        fields(body["result"], ("key", "runs"), "parent drawing result")
        equal(body["result"]["key"], row["key"], "parent drawing key")
        equal([run["scenario"] for run in body["result"]["runs"]],
              [scene["id"] for scene in row["scenes"]], "parent scenario order")
    fields(saved, ("key", "rows"), "new drawing result")
    equal(saved["key"], row["key"], "new drawing key")
    expected_length = len(row["scenes"]) + sum(row["diagnostic_counts"].values())
    equal(len(saved["rows"]), expected_length, "complete new comparison rows")
    position = 0
    for j, (left, right) in enumerate(zip(expected["result"]["runs"], actual["result"]["runs"])):
        fingerprint = digest(left["result"])
        identity = {"kind": "production", "scenario": left["scenario"], "index": None,
                    "input_sha256": row["scenes"][j]["raw_sha256"]}
        inspect_pair(saved["rows"][position], identity, left["result"], right["result"], fingerprint, number + j)
        position += 1
        for item in (left, right):
            old_timing(item["timings"], fingerprint, number + j)
        equal(left["copy_counts"], right["copy_counts"], "production copy-count preservation")
        count = row["diagnostic_counts"].get(left["scenario"], 0)
        equal([len(left["diagnostics"]), len(right["diagnostics"])], [count, count], "diagnostic census")
        for k, (a, b) in enumerate(zip(left["diagnostics"], right["diagnostics"])):
            equal([a["index"], b["index"]], [k, k], "diagnostic index")
            equal(a["input_sha256"], b["input_sha256"], "diagnostic input correspondence")
            fingerprint = digest(a["outcome"])
            identity = {"kind": "diagnostic", "scenario": left["scenario"], "index": k,
                        "input_sha256": a["input_sha256"]}
            inspect_pair(saved["rows"][position], identity, a["outcome"], b["outcome"], fingerprint, number + j + k)
            position += 1
            for item in (a, b):
                old_timing(item["timings"], fingerprint, number + j + k)
            equal(a["copy_counts"], b["copy_counts"], "diagnostic copy-count preservation")
    equal(position, expected_length, "all saved rows consumed")


def inspect_rules(manifest, batch, saved, parent_cases):
    """Check one untimed return per version plus all four parent full rule bodies."""
    expected, actual = [bound(batch[name]) for name in ("expected_reference", "actual_reference")]
    equal(expected, actual, "complete parent rule shard correspondence")
    for body in (expected, actual):
        fields(body, ("manifest_sha256", "input_sha256", "rows"), "parent rule envelope")
        equal([body["manifest_sha256"], body["input_sha256"]],
              [manifest["parent_manifest_sha256"], batch["cases_sha256"]], "parent rule binding")
    equal([len(saved), len(expected["rows"]), len(parent_cases)], [len(batch["cases"])] * 3, "rule coverage")
    for declaration, frozen, a, b, record in zip(batch["cases"], parent_cases, expected["rows"], actual["rows"], saved):
        fields(record, (*declaration, "output_sha256", "legacy_hashes", "canonical_hashes"), "new rule fields")
        for row in (a, b, record):
            equal({key: row[key] for key in declaration}, declaration, "rule declaration identity")
        bodies = [a["baseline"], a["outcome"], b["baseline"], b["outcome"]]
        fingerprint = digest(bodies[0])
        for body in bodies:
            equal(body, bodies[0], "every complete parent rule body")
            equal(body["original_input"], frozen["document"], "literal frozen rule input")
            equal(digest(body["original_input"]), declaration["input_sha256"], "frozen rule input hash")
        equal([a["baseline_sha256"], a["outcome_sha256"], b["baseline_sha256"],
               b["outcome_sha256"], record["output_sha256"]], [fingerprint] * 5, "rule body hashes")
        equal([record["legacy_hashes"], record["canonical_hashes"]], [[fingerprint]] * 2,
              "exactly one untimed comparison return per version")


def summary(drawings, rule_count):
    """Rebuild all integer sums, ratio denominators and median aggregations."""
    result = {}
    for kind in ("production", "diagnostic"):
        items = [row for drawing in drawings for row in drawing["rows"] if row["kind"] == kind]
        repeats = []
        for repeat in range(2):
            old = sum(row["timings"][repeat]["legacy_ns"] for row in items)
            new = sum(row["timings"][repeat]["canonical_ns"] for row in items)
            repeats.append({"repeat": repeat, "legacy_ns": old, "canonical_ns": new,
                            "canonical_over_legacy": new / old if old else None})
        ratios = []
        for row in items:
            old = median(t["legacy_ns"] for t in row["timings"])
            if old > 0:
                ratios.append(median(t["canonical_ns"] for t in row["timings"]) / old)
        result[kind] = {"items": len(items), "repetitions": repeats,
                        "median_item_ratio": median(ratios) if ratios else None}
    count = sum(result[kind]["items"] for kind in ("production", "diagnostic"))
    result["work"] = {"timed_items": count, "groups_per_version": 2 * count, "timed_groups": 4 * count,
        "timed_actual_comparisons_per_version": 8 * count, "timed_actual_comparisons": 16 * count,
        "large_serializations_legacy": 26 * count, "large_serializations_canonical": 10 * count,
        "untimed_rule_cases": rule_count, "untimed_rule_comparisons": 2 * rule_count,
        "algorithm_runs": 0, "oracle_searches": 0}
    return result


def clock_source_note(manifest):
    """Distinguish the independently inspected clock from an inherited label.

    Inspect executable syntax only; never import or execute the benchmark source.
    The manifest's environment dictionary is inherited unchanged from owned and
    therefore carries its older seconds-clock label. Actual calls and durations
    are independently bound to perf_counter_ns and integer *_ns fields here.
    """
    name = "scripts/validate_quaternary_canonical_compare.py"
    equal(file_hash(name), manifest["source_sha256"][name], "clock source hash binding")
    tree = ast.parse(location(name).read_text(encoding="utf-8-sig"), filename=name)
    imports = [alias.name for node in tree.body if isinstance(node, ast.ImportFrom)
               and node.module == "time" for alias in node.names]
    equal(imports, ["perf_counter_ns"], "actual benchmark clock import")
    clocks = {}
    for function in ("paired", "execute"):
        nodes = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == function]
        require(len(nodes) == 1, "unique clock-bearing function")
        calls = [node for node in ast.walk(nodes[0]) if isinstance(node, ast.Call)
                 and isinstance(node.func, ast.Name) and node.func.id in ("perf_counter", "perf_counter_ns")]
        equal([node.func.id for node in calls], ["perf_counter_ns", "perf_counter_ns"],
              "nanosecond start/end calls in " + function)
        require(all(not node.args and not node.keywords for node in calls), "unmodified clock invocation")
        clocks[function] = len(calls)
    equal(manifest["environment"]["wall_timer"], "time.perf_counter", "inherited environment clock label")
    return {"source": name, "source_sha256": manifest["source_sha256"][name],
            "source_ast_import_and_call_sites_verified": True, "clock_calls_per_function": clocks,
            "actual_clock": "time.perf_counter_ns", "stored_duration_unit": "integer nanoseconds",
            "inherited_environment_wall_timer_label": "time.perf_counter",
            "inherited_label_is_not_actual_new_benchmark_clock": True,
            "scope": "Source syntax and saved integer *_ns metadata are consistent. The inherited "
                     "owned environment label is stale; frozen source or evidence was not rewritten. "
                     "No historical timer was remeasured."}


def main():
    """Inspect saved artifacts and exclusively publish the self-bound receipt."""
    require(not location(DESTINATION).exists(), "independent review already exists")
    script = Path(__file__).resolve().relative_to(ROOT).as_posix()
    script_hash = file_hash(script)
    manifest, report, check = [read(name) for name in (MANIFEST, REPORT, CHECK)]
    mh, rh, ch = [file_hash(name) for name in (MANIFEST, REPORT, CHECK)]
    equal([manifest["schema_version"], manifest["version"], report["schema_version"], report["version"]],
          [1, VERSION, 1, VERSION], "experiment schema")
    verify_bytes(manifest["source_sha256"])
    clock_note = clock_source_note(manifest)
    equal(manifest["resources"], RESOURCES, "frozen comparison resources")
    equal([manifest["formal_groups_before_freeze"], manifest["algorithm_runs"], manifest["oracle_searches"]],
          [0, 0, 0], "prefreeze nonexecution")
    parent, ancestor_refs = ancestry(manifest)
    equal(report["manifest_sha256"], mh, "new report binding")
    equal(report["scope"], manifest["scope"], "unchanged benchmark scope")
    execution = report["execution"]
    fields(execution, ("workers", "resumed", "environment", "main_wall_ns", "algorithm_runs", "oracle_searches"),
           "execution")
    equal([execution[k] for k in ("workers", "resumed", "environment", "algorithm_runs", "oracle_searches")],
          [1, 0, manifest["environment"], 0, 0], "no-resume single-worker conditions")
    require(type(execution["main_wall_ns"]) is int and execution["main_wall_ns"] >= 0, "main duration")
    equal([len(report["checkpoints"]), len(report["rule_checkpoints"])], [537, 48], "new shard coverage")
    refs = report["checkpoints"] + report["rule_checkpoints"]
    require(len({ref["path"] for ref in refs}) == 585, "unique new metadata references")
    drawings, rule_count = [], 0
    for i, (row, ref) in enumerate(zip(manifest["records"], report["checkpoints"])):
        saved = bound(ref)
        fields(saved, ("manifest_sha256", "record_sha256", "result"), "new drawing envelope")
        equal([saved["manifest_sha256"], saved["record_sha256"]], [mh, digest(row)], "new drawing binding")
        inspect_drawing(manifest, row, saved["result"], i)
        drawings.append(saved["result"])
        if (i + 1) % 100 == 0:
            print(json.dumps({"independently_checked_drawings": i + 1}), flush=True)
    for batch, ref in zip(manifest["rules"], report["rule_checkpoints"]):
        saved = bound(ref)
        fields(saved, ("manifest_sha256", "record_sha256", "rows"), "new rule envelope")
        equal([saved["manifest_sha256"], saved["record_sha256"]], [mh, digest(batch)], "new rule binding")
        offset = batch["offset"]
        inspect_rules(manifest, batch, saved["rows"], parent["rules"][offset:offset + 128])
        rule_count += len(saved["rows"])
    rebuilt = summary(drawings, rule_count)
    equal(rebuilt, report["summary"], "independently rebuilt entire local benchmark summary")
    equal([rebuilt["production"]["items"], rebuilt["diagnostic"]["items"], rule_count],
          [975, 1846, 6120], "complete fixed population")
    measured = sum(row[name + "_ns"] for kind in ("production", "diagnostic")
                   for row in rebuilt[kind]["repetitions"] for name in ("legacy", "canonical"))
    require(measured <= execution["main_wall_ns"], "summed group clocks exceed containing main wall")
    require(check["passed"] is True, "new saved check unsuccessful")
    equal([check["manifest_sha256"], check["report_sha256"], check["source_sha256"], check["counts"], check["summary"]],
          [mh, rh, manifest["source_sha256"], COUNTS, rebuilt], "new saved-check bindings")
    for flag in ("all_complete_saved_outputs_equal", "all_hashes_preserved", "coverage_and_recorded_timings_verified"):
        require(check[flag] is True, "new saved-check flag " + flag)
    equal([check[k] for k in ("timed_group_reruns", "new_comparator_reruns", "algorithm_runs", "oracle_searches")],
          [0] * 4, "new checker nonexecution")
    verify_bytes(manifest["source_sha256"])
    verify_bytes(PARENT_HASHES)
    verify_bytes(parent["input_sha256"])
    verify_bytes(ancestor_refs)
    verify_bytes(REFERENCES)
    equal([file_hash(MANIFEST), file_hash(REPORT), file_hash(CHECK), file_hash(script)],
          [mh, rh, ch, script_hash], "review input/source drift")
    result = {"schema_version": 1, "version": "quaternary-canonical-compare-independent-review-v1",
              "passed": True, "created_at_utc": datetime.now(timezone.utc).isoformat(),
              "review_script": script, "review_script_sha256": script_hash,
              "manifest_sha256": mh, "report_sha256": rh, "check_sha256": ch,
              "source_count": 312, "preserved_source_count": 307, "input_count": 7,
              "all_frozen_sources_and_direct_input_bytes_verified": True,
              "owned_six_direct_ancestor_inputs_byte_hashes_verified": True,
              "explicit_parent_referenced_files_byte_checked": len(ancestor_refs),
              "upstream_full_input_shards": 1170, "new_metadata_shards": 585,
              "all_complete_saved_expected_actual_bodies_equal": True,
              "all_scene_diagnostic_and_rule_identities_and_input_hashes_verified": True,
              "two_repetition_ABBA_and_all_return_hashes_verified": True,
              "timed_return_fingerprints_checked": 45136,
              "untimed_rule_return_fingerprints_checked": 12240,
              "historical_return_fingerprints_checked": 22568,
              "counts": COUNTS, "summary": rebuilt, "execution": execution,
              "summed_group_ns": measured, "main_wall_minus_groups_ns": execution["main_wall_ns"] - measured,
              "all_group_sums_contained_in_main_wall": True,
              "clock_metadata_note": clock_note,
              "new_metadata_byte_hashes": {ref["path"]: ref["sha256"] for ref in refs},
              "project_module_imports": 0, "new_comparator_runs": 0, "timed_group_reruns": 0,
              "algorithm_runs": 0, "oracle_searches": 0, "historical_clock_remeasurements": 0,
              "scope": "Complete independently parsed saved owned versus workflow-cost bodies and metadata; "
                       "four comparison calls reuse the same actual saved object per timed group. "
                       "No four-history-return replay, new algorithm run, comparator re-execution, "
                       "historical clock remeasurement or full-workflow speedup claim."}
    with location(DESTINATION).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, ensure_ascii=False, indent=2, allow_nan=False)
        stream.write("\n")
    print(json.dumps({"passed": True, "output": DESTINATION, "summary": rebuilt}, ensure_ascii=False, indent=2), flush=True)


class SyntheticChecks(unittest.TestCase):
    """Exercise audit failure boundaries without loading real experiment inputs."""

    def setUp(self):
        """Create a literal synthetic input, output and balanced timing record."""
        self.body = {"original_input": {"names": [1, 2]}, "trace": [{"value": 1}]}
        self.fp = digest(self.body)
        self.identity = {"kind": "production", "scenario": "synthetic", "index": None,
                         "input_sha256": digest(self.body["original_input"])}
        self.times = [{"repeat": r, "order": ["legacy", "canonical"] if r == 0 else ["canonical", "legacy"],
                       "legacy_ns": 20 + r, "canonical_ns": 10 + r,
                       "legacy_hashes": [self.fp] * 4, "canonical_hashes": [self.fp] * 4} for r in range(2)]
        self.row = {**self.identity, "output_sha256": self.fp, "timings": self.times}

    def test_complete_pair_and_summary(self):
        """Accept full equality and reconstruct exact group/comparison accounting."""
        inspect_pair(self.row, self.identity, self.body, deepcopy(self.body), self.fp, 0)
        result = summary([{"rows": [self.row]}], 1)
        self.assertEqual(result["work"]["timed_actual_comparisons"], 16)
        self.assertEqual(result["production"]["repetitions"][0]["legacy_ns"], 20)
        self.assertEqual(result["diagnostic"]["median_item_ratio"], None)

    def test_scalar_type_difference(self):
        """A numerically equal but different JSON scalar must not pass."""
        changed = deepcopy(self.body)
        changed["trace"][0]["value"] = True
        with self.assertRaises(AssertionError):
            inspect_pair(self.row, self.identity, self.body, changed, self.fp, 0)

    def test_bool_duration(self):
        """Python bool is an int subclass but not an admissible nanosecond value."""
        self.times[0]["legacy_ns"] = True
        with self.assertRaises(AssertionError):
            new_timing(self.times, self.fp, 0)

    def test_order_and_missing_return(self):
        """Reject incorrect parity and incomplete comparison return coverage."""
        with self.assertRaises(AssertionError):
            new_timing(self.times, self.fp, 1)
        self.times[0]["canonical_hashes"].pop()
        with self.assertRaises(AssertionError):
            new_timing(self.times, self.fp, 0)

    def test_mutated_identity_and_extra_field(self):
        """A correct final result cannot mask changed input binding or extra data."""
        self.row["input_sha256"] = "0" * 64
        with self.assertRaises(AssertionError):
            inspect_pair(self.row, self.identity, self.body, self.body, self.fp, 0)
        self.row = {**self.identity, "output_sha256": self.fp, "timings": self.times, "ignored": True}
        with self.assertRaises(AssertionError):
            inspect_pair(self.row, self.identity, self.body, self.body, self.fp, 0)

    def test_nonfinite_and_path_traversal(self):
        """Never silently accept nonfinite JSON or nonportable evidence paths."""
        with self.assertRaises(ValueError):
            encoded({"value": float("nan")})
        for path in ("../escape", "C:/private/file", "outputs\\wrong.json"):
            with self.assertRaises(AssertionError):
                location(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="only synthetic checks, without reading archives")
    options = parser.parse_args()
    if options.self_test:
        unittest.main(argv=[__file__], exit=True)
    else:
        main()
