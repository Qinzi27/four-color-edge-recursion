"""Independently inspect owned-closure saved artifacts with the standard library.

This experiment-specific review imports no project modules and executes no
producer, propagator, detector, oracle, or historical mathematical checker.
It reconstructs declared rule inputs, checks literal JSON and byte bindings,
and recomputes arithmetic from saved rounds and recorded timing fields.
"""

from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from math import isfinite
from pathlib import Path
from statistics import median
import gzip
import json


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "outputs/quaternary-triangle-saturation-owned-"
MANIFEST = PREFIX + "manifest-2026-10-03.json.gz"
REPORT = PREFIX + "2026-10-03.json.gz"
CHECK = PREFIX + "check-2026-10-03.json"
DESTINATION = ROOT / (PREFIX + "summary-review-2026-10-04.json")
EXPECTED_MANIFEST = "74f4a763b394bc8671b97187e8e95086f4004978c50a34cecc8a056a2ab0d25e"
EXPECTED_REPORT = "8d760e95a67d295bd61e7e1ae1a915ddf14c5d4087a3936c6dd0c7258df0fcd3"
FIELDS = ("closure_calls", "outer_rounds", "old_direct_deepcopies",
          "new_direct_deepcopies", "eliminated_direct_deepcopies")
REFERENCES = {}


def require(condition, message):
    """Keep checks active even when Python assertions are disabled."""
    if not condition:
        raise AssertionError(message)


def encoded(value):
    """Keep JSON scalar types distinct, including bool/int and int/float."""
    return json.dumps(value, sort_keys=True, ensure_ascii=False,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def equal(actual, expected, label):
    """Compare full canonical JSON, not only final colors or a digest."""
    require(encoded(actual) == encoded(expected), label)


def digest(value):
    """Reimplement the documented portable-JSON fingerprint convention."""
    return sha256(encoded(value)).hexdigest()


def location(name):
    """Require portable relative paths within this repository."""
    relative = Path(name)
    require(not relative.is_absolute() and ".." not in relative.parts, "nonportable path")
    return ROOT / relative


def file_hash(name):
    """Read file bytes in chunks, independently of project hash utilities."""
    hasher = sha256()
    with location(name).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            hasher.update(block)
    return hasher.hexdigest()


def read(name):
    """Decode an existing JSON/gzip artifact without changing it."""
    path = location(name)
    opener = gzip.open if name.endswith(".gz") else open
    with opener(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def bound(ref):
    """Verify a checkpoint's physical bytes before inspecting its contents."""
    equal(sorted(ref), ["path", "sha256"], "reference fields")
    actual = file_hash(ref["path"])
    equal(actual, ref["sha256"], "checkpoint byte hash: " + ref["path"])
    if ref["path"] in REFERENCES:
        equal(REFERENCES[ref["path"]], actual, "duplicate reference hash")
    REFERENCES[ref["path"]] = actual
    return read(ref["path"])


def verify_bytes(mapping, label):
    """Check frozen files before and after the complete saved review."""
    for name, expected in mapping.items():
        equal(file_hash(name), expected, label + ": " + name)


def document(sides, edges):
    """Describe the declared literal separator graph, without graph inference."""
    return {"sides": list(sides), "lines": [
        {"id": "E" + str(i), "left": sides[a], "right": sides[b], "kind": "separator"}
        for i, (a, b) in enumerate(edges)]}


def patterns(size):
    """Independently expand the 21 declared domain patterns in frozen order."""
    out = []
    for color in range(1, 5):
        triple = [x for x in range(1, 5) if x != color]
        domains = [triple[:] for _ in range(3)] + [list(range(1, 5)) for _ in range(size - 3)]
        out.append(("omit-" + str(color), "triangle-triple-target-full", color, None, domains))
    for index, side in enumerate("abc"):
        for color in range(1, 5):
            triple = [x for x in range(1, 5) if x != color]
            domains = [triple[:] for _ in range(3)] + [list(range(1, 5)) for _ in range(size - 3)]
            domains[index] = list(range(1, 5))
            out.append((f"relax-{side}-omit-{color}", "one-triangle-vertex-relaxed-control",
                        color, side, domains))
    out.append(("four-colors", "all-four-color-control", None, None,
                [list(range(1, 5)) for _ in range(size)]))
    for color in range(1, 5):
        triple = [x for x in range(1, 5) if x != color]
        out.append(("all-triple-omit-" + str(color), "all-triple-vacuity-control", color,
                    None, [triple[:] for _ in range(size)]))
    return out


def source_cases():
    """Rebuild declarations only; never enumerate satisfying assignments."""
    cases = []
    edge_order = list(combinations(range(4), 2))
    for mask in range(64):
        graph = document(list("abct"), [edge for bit, edge in enumerate(edge_order) if mask & (1 << bit)])
        for suffix, pattern, color, side, domains in patterns(4):
            cases.append({"id": f"saturation-mask-{mask:02x}-{suffix}",
                          "family": "all-four-vertex-simple-graphs", "domain_pattern": pattern,
                          "edge_mask": mask, "endpoint_mask": None, "excluded_color": color,
                          "relaxed_side": side, "document": graph, "equal_names": [], "domains": domains})
    for mask in range(8):
        edges = [(0, 1), (0, 2), (1, 2)] + [(v, 3 + ((mask >> v) & 1)) for v in range(3)]
        graph = document(["a", "b", "c", "t0", "t1"], edges)
        for suffix, pattern, color, side, domains in patterns(5):
            cases.append({"id": f"saturation-eq-lift-{mask}-{suffix}",
                          "family": "five-vertex-target-eq-lifts", "domain_pattern": pattern,
                          "edge_mask": None, "endpoint_mask": mask, "excluded_color": color,
                          "relaxed_side": side, "document": graph,
                          "equal_names": [["t0", "t1"]], "domains": domains})
    require(len(cases) == 1512, "original rule declaration size")
    templates = [next(case for case in cases if case["id"] == "saturation-mask-3f-omit-1")]
    templates += [next(case for case in cases if case["id"] == f"saturation-eq-lift-{i}-omit-1")
                  for i in range(8)]
    for number, template in enumerate(templates):
        for color in range(1, 5):
            for mask in range(8):
                for target in range(16):
                    domains = [[x for x in range(1, 5) if not (mask & (1 << i)) or x != color]
                               for i in range(3)]
                    targets = [x for x in range(1, 5) if target & (1 << (x - 1))]
                    domains += [targets[:] for _ in template["document"]["sides"][3:]]
                    cases.append({"id": f"gate-{number}-{color}-{mask}-{target}",
                                  "family": "gate-target-domain-cube", "document": template["document"],
                                  "domains": domains, "equal_names": template["equal_names"]})
    require(len(cases) == 6120, "all rule declaration size")
    return cases


def transformed(case):
    """Encode a premise singleton with 2, and each other retained color with 1."""
    raw = deepcopy(case["document"])
    require("anchors" not in raw and "states" not in raw, "unexpected template premise")
    require(len(raw["sides"]) == len(case["domains"]), "side/domain size")
    states = {}
    for side, domain in zip(raw["sides"], case["domains"]):
        retained = set(domain)
        digit = "2" if len(retained) == 1 else "1"
        states[side] = "".join(digit if c in retained else "0" for c in range(1, 5))
    raw["states"] = states
    raw["equal_names"] = deepcopy(case["equal_names"])
    return {"id": case["id"], "family": case["family"], "source_case_sha256": digest(case),
            "document": raw, "input_sha256": digest(raw)}


def copies(outcome, production):
    """Count saved outer rounds and apply only the declared local-copy formula."""
    closures = [phase["outcome"] for phase in outcome["run"]["phases"]] if production else [outcome]
    rounds = 0
    for closure in closures:
        steps = closure["triangle_saturation"]["rounds"]
        require(type(steps) is list and len(steps) > 0, "empty saved closure rounds")
        rounds += len(steps)
    calls = len(closures)
    return dict(zip(FIELDS, (calls, rounds, 3 * calls + 2 * rounds,
                             3 * calls + rounds, rounds)))


def validate_clocks(records, fingerprint, parity):
    """Validate recorded call fingerprints/order; do not claim to remeasure clocks."""
    require(type(records) is list and len(records) == 2, "paired repetitions")
    for repeat, row in enumerate(records):
        equal(sorted(row), sorted(("repeat", "order", "old_seconds", "new_seconds",
                                   "old_sha256", "new_sha256")), "clock fields")
        equal(row["repeat"], repeat, "repeat index")
        order = ["old", "new"] if (repeat + parity) % 2 == 0 else ["new", "old"]
        equal(row["order"], order, "frozen parity/ABBA sequence")
        for implementation in ("old", "new"):
            seconds = row[implementation + "_seconds"]
            require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0,
                    "invalid duration")
            equal(row[implementation + "_sha256"], fingerprint, "timed result hash")


def group_summary(items):
    """Recompute two total ratios and the median of per-item median-time ratios."""
    copy_totals = {field: sum(item["copies"][field] for item in items) for field in FIELDS}
    repetitions = []
    for repeat in range(2):
        old = sum(item["timings"][repeat]["old_seconds"] for item in items)
        new = sum(item["timings"][repeat]["new_seconds"] for item in items)
        repetitions.append({"repeat": repeat, "old_seconds": old, "new_seconds": new,
                            "new_over_old": new / old if old else None})
    item_ratios = []
    for item in items:
        old = median(row["old_seconds"] for row in item["timings"])
        new = median(row["new_seconds"] for row in item["timings"])
        if old > 0:
            item_ratios.append(new / old)
    return {"items": len(items), "copy_counts": copy_totals, "paired_repetitions": repetitions,
            "median_item_ratio": median(item_ratios) if item_ratios else None}


def main():
    """Inspect all artifacts, then exclusively write a completed review receipt."""
    require(not DESTINATION.exists(), "review destination already exists")
    equal(file_hash(MANIFEST), EXPECTED_MANIFEST, "pinned manifest bytes")
    equal(file_hash(REPORT), EXPECTED_REPORT, "pinned report bytes")
    manifest, report = read(MANIFEST), read(REPORT)
    require(len(manifest["source_sha256"]) == 302 and len(manifest["input_sha256"]) == 6,
            "source/direct-input coverage")
    verify_bytes(manifest["source_sha256"], "initial frozen source bytes")
    verify_bytes(manifest["input_sha256"], "initial direct-input bytes")
    equal(manifest["resources"], {"workers": 1, "paired_repetitions": 2, "decision_limit": 128,
          "probe_limit": 8192, "oracle_searches": 0, "rule_batch_size": 128,
          "rule_calls_per_version": 1, "warmup_calls": 0, "work_log": False, "profiling": False},
          "declared resources")
    equal([manifest["producer_or_propagator_runs_before_freeze"], manifest["oracle_searches_before_freeze"]],
          [0, 0], "pre-freeze execution claims")
    archives = {}
    for kind in ("prefilter", "profile"):
        prefix = "outputs/quaternary-triangle-saturation-" + kind + "-"
        names = [prefix + "manifest-2026-10-03.json.gz", prefix + "2026-10-03.json.gz",
                 prefix + "check-2026-10-03.json"]
        old_manifest, old_report, old_check = [read(name) for name in names]
        equal(old_report["manifest_sha256"], file_hash(names[0]), "direct report manifest")
        equal(old_check["manifest_sha256"], file_hash(names[0]), "direct check manifest")
        equal(old_check["report_sha256"], file_hash(names[1]), "direct check report")
        equal(old_check["source_sha256"], old_manifest["source_sha256"], "direct check sources")
        flags = (["passed", "all_producer_outputs_exactly_equal", "all_conditional_outputs_exactly_equal",
                  "all_rule_evidence_verified", "all_actual_work_verified"] if kind == "prefilter"
                 else ["passed", "all_full_outputs_equal", "profile_arithmetic_verified"])
        require(all(old_check.get(flag) is True for flag in flags), "direct archive success flags")
        equal(len(old_report["checkpoints"]), len(old_manifest["records"]), "direct archive coverage")
        equal(manifest["direct_archive_hashes"][kind], file_hash(names[0]), "direct archive hash")
        archives[kind] = (old_manifest, old_report)
    pref_manifest, pref_report = archives["prefilter"]
    prof_manifest, prof_report = archives["profile"]
    require(len(prof_manifest["source_sha256"]) == 295, "prior 295 source count")
    equal({p: manifest["source_sha256"][p] for p in prof_manifest["source_sha256"]},
          prof_manifest["source_sha256"], "all 295 prior source entries preserved")
    require(len(set(manifest["source_sha256"]) - set(prof_manifest["source_sha256"])) == 7,
            "seven added source entries")
    equal(prof_manifest["input_sha256"], {p: h for p, h in manifest["input_sha256"].items()
                                         if "-prefilter-" in p}, "profile ancestry")
    equal(manifest["archive_hashes"], pref_manifest["archive_hashes"], "original ancestor hashes")
    equal(manifest["histories"], pref_manifest["histories"], "history scope")
    rows, rules = manifest["records"], manifest["rules"]
    source = source_cases()
    expected_rules = [transformed(case) for case in source]
    equal(rules, expected_rules, "all independently reconstructed rule inputs")
    equal(manifest["rules_sha256"], digest(expected_rules), "entire rule input list hash")
    equal(pref_manifest["rules_sha256"], digest(source), "entire prior rule declaration hash")
    require(len({rule["id"] for rule in rules}) == 6120, "unique rule IDs")
    census = {"drawings": len(rows), "eligibility": dict(Counter(row["eligibility"] for row in rows)),
              "scenes": sum(len(row["scenes"]) for row in rows),
              "diagnostics": sum(sum(row["diagnostic_counts"].values()) for row in rows),
              "rule_cases": len(rules)}
    equal(census, {"drawings": 537, "eligibility": {"geometry_error": 12, "ready": 488,
          "geometry_audit_error": 37}, "scenes": 975, "diagnostics": 1846, "rule_cases": 6120},
          "expected denominator census")
    equal(manifest["counts"], census, "manifest census")
    equal([report["schema_version"], report["version"], report["manifest_sha256"]],
          [1, manifest["version"], EXPECTED_MANIFEST], "new report header")
    equal([len(report["checkpoints"]), len(report["rule_checkpoints"])], [537, 48], "new shard coverage")
    new_refs = report["checkpoints"] + report["rule_checkpoints"]
    require(len({ref["path"] for ref in new_refs}) == 585, "unique new shards")
    production, diagnostics, rule_totals = [], [], dict.fromkeys(FIELDS, 0)
    statuses, per_drawing = Counter(), []
    for index, (record, ref) in enumerate(zip(rows, report["checkpoints"])):
        # Record identities are bound both to direct manifests and their referenced checkpoints.
        original_fields = {k: v for k, v in record.items() if k not in
                           ("prefilter_reference", "prefilter_record_sha256", "profile_reference", "profile_record_sha256")}
        equal(original_fields, pref_manifest["records"][index], "retained prefilter record")
        for kind, (old_manifest, old_report) in archives.items():
            equal(record[kind + "_reference"], old_report["checkpoints"][index], "direct reference order")
            equal(record[kind + "_record_sha256"], digest(old_manifest["records"][index]), "direct record hash")
            for field in ("key", "geometry", "eligibility"):
                equal(record[field], old_manifest["records"][index][field], "direct record " + field)
        stored = bound(ref)
        equal(sorted(stored), ["manifest_sha256", "record_sha256", "result"], "new graph wrapper fields")
        equal([stored["manifest_sha256"], stored["record_sha256"]],
              [EXPECTED_MANIFEST, digest(record)], "new graph manifest/record binding")
        current = stored["result"]
        equal(sorted(current), ["key", "runs"], "new graph fields")
        equal(current["key"], record["key"], "new graph key")
        scene_ids = [scene["id"] for scene in record["scenes"]]
        equal([run["scenario"] for run in current["runs"]], scene_ids, "new scene order")
        baseline = bound(record["production_reference"])
        equal([baseline["manifest_sha256"], baseline["record_sha256"]],
              [manifest["archive_hashes"]["production"], record["production_record_sha256"]], "original graph binding")
        equal([baseline["row"]["key"], baseline["row"]["eligibility"]],
              [record["key"], record["eligibility"]], "original graph identity")
        originals = [run for run in baseline["row"]["runs"] if run["policy"] == "triangle-saturation"]
        equal([run["scenario"] for run in originals], scene_ids, "original scene order")
        direct_runs = {}
        for kind in ("prefilter", "profile"):
            old = bound(record[kind + "_reference"])
            equal([old["manifest_sha256"], old["record_sha256"]],
                  [manifest["direct_archive_hashes"][kind], record[kind + "_record_sha256"]], "direct checkpoint binding")
            equal(old["result"]["key"], record["key"], "direct checkpoint key")
            direct_runs[kind] = old["result"]["runs"]
            equal([run["scenario"] for run in direct_runs[kind]], scene_ids, "direct checkpoint scenes")
        conditions = {}
        if record["diagnostic_part"] is not None:
            part = bound(record["diagnostic_part"])
            equal([part["upstream"], part["key"]], [record["support_reference"], record["key"]], "conditional origin")
            support = bound(record["support_reference"])
            equal([support["manifest_sha256"], support["record_sha256"]],
                  [manifest["archive_hashes"]["support"], record["support_record_sha256"]], "support checkpoint binding")
            full_parts = [{"scenario": item["scenario"], "conditionals": item["scan"]["conditional_records"]}
                          for item in support["row"]["runs"] if item["scan"]["conditional_records"]]
            equal(part["scenes"], full_parts, "conditional full source bodies")
            conditions = {item["scenario"]: item["conditionals"] for item in part["scenes"]}
            require(len(conditions) == len(part["scenes"]), "unique conditional scenarios")
        equal({key: len(value) for key, value in conditions.items()}, record["diagnostic_counts"], "conditional census")
        diagnostic_count = 0
        for j, (run, original, scene) in enumerate(zip(current["runs"], originals, record["scenes"])):
            equal(sorted(run), sorted(("scenario", "result", "timings", "copy_counts", "diagnostics")), "new run fields")
            require(original["execution"] == "audited", "original producer was not audited")
            equal([digest(original["raw_document"]), digest(original["result"]), digest(original["audit"])],
                  [scene["raw_sha256"], scene["envelope_sha256"], scene["audit_sha256"]], "original scene fingerprints")
            equal(run["result"], original["result"], "full original production output equality")
            equal(run["result"]["original_input"], original["raw_document"], "literal production input")
            for kind in direct_runs:
                equal(run["result"], direct_runs[kind][j]["result"], "full direct output equality")
            validate_clocks(run["timings"], scene["envelope_sha256"], index + j)
            counts = copies(run["result"], True)
            equal(run["copy_counts"], counts, "production local-copy formula")
            production.append({"timings": run["timings"], "copies": counts})
            expected_conditions = conditions.get(run["scenario"], [])
            equal(len(run["diagnostics"]), len(expected_conditions), "saved conditional output count")
            for k, (item, expected) in enumerate(zip(run["diagnostics"], expected_conditions)):
                equal(sorted(item), sorted(("index", "input_sha256", "outcome", "timings", "copy_counts")), "conditional fields")
                equal([item["index"], item["input_sha256"]], [k, digest(expected["input"])], "conditional input identity")
                equal(item["outcome"], expected["outcome"], "full conditional output equality")
                equal(item["outcome"]["original_input"], expected["input"], "literal conditional input")
                validate_clocks(item["timings"], digest(expected["outcome"]), index + j + k)
                counts = copies(item["outcome"], False)
                equal(item["copy_counts"], counts, "conditional local-copy formula")
                diagnostics.append({"timings": item["timings"], "copies": counts})
                diagnostic_count += 1
        per_drawing.append({"key": record["key"], "scenes": len(current["runs"]), "diagnostics": diagnostic_count,
                            "checkpoint_sha256": ref["sha256"]})
        if (index + 1) % 100 == 0:
            print(json.dumps({"independently_reviewed_drawings": index + 1}), flush=True)
    rule_count = 0
    for batch_index, ref in enumerate(report["rule_checkpoints"]):
        start = batch_index * 128
        batch = rules[start:start + 128]
        saved = bound(ref)
        equal(sorted(saved), ["input_sha256", "manifest_sha256", "rows"], "new rule wrapper fields")
        equal([saved["manifest_sha256"], saved["input_sha256"]],
              [EXPECTED_MANIFEST, digest(batch)], "new rule batch binding")
        equal(len(saved["rows"]), len(batch), "new rule batch size")
        prior = bound(pref_report["rule_checkpoints"][batch_index])
        equal([prior["manifest_sha256"], prior["input_sha256"]],
              [manifest["direct_archive_hashes"]["prefilter"], digest(source[start:start + 128])], "prior source rule batch")
        equal(len(prior["rows"]), len(batch), "prior rule batch size")
        for case, item, old in zip(batch, saved["rows"], prior["rows"]):
            equal(sorted(item), sorted(("id", "input_sha256", "source_case_sha256", "baseline", "outcome",
                                        "baseline_sha256", "outcome_sha256", "copy_counts")), "new rule row fields")
            equal([item["id"], item["input_sha256"], item["source_case_sha256"]],
                  [case["id"], case["input_sha256"], case["source_case_sha256"]], "rule row identities")
            equal([old["id"], old["input_sha256"]], [case["id"], case["source_case_sha256"]], "prior rule source identity")
            equal(item["baseline"], item["outcome"], "complete baseline/owned rule equality")
            for field in ("baseline", "outcome"):
                equal(item[field + "_sha256"], digest(item[field]), "full rule output fingerprint")
                equal(item[field]["original_input"], case["document"], "full declared rule premises")
            counts = copies(item["outcome"], False)
            equal(item["copy_counts"], counts, "rule local-copy formula")
            for field in FIELDS:
                rule_totals[field] += counts[field]
            statuses[item["outcome"]["status"]] += 1
            rule_count += 1
    summary = {"production": group_summary(production), "diagnostics": group_summary(diagnostics),
               "rules": {"cases": rule_count, "copy_counts": rule_totals, "status_counts": dict(statuses)}}
    equal([len(production), len(diagnostics), rule_count], [975, 1846, 6120], "completed saved output denominators")
    equal(report["summary"], summary, "independent report summary reconstruction")
    execution = report["execution"]
    equal([execution["workers"], execution["environment"], execution["new_oracle_searches"]],
          [1, manifest["environment"], 0], "execution conditions")
    for field, maximum in (("resumed_drawings", 537), ("resumed_rule_batches", 48)):
        require(type(execution[field]) is int and 0 <= execution[field] <= maximum, "resume count")
    require(type(execution["wall_seconds"]) in (float, int) and isfinite(execution["wall_seconds"])
            and execution["wall_seconds"] >= 0, "execution wall duration")
    equal(execution["timing_scope"], "prefilter versus owned calls only; no profiling or work_log; "
          "rule regression comparisons untimed; copy counts derived outside timers", "execution timing scope")
    # Only conclude after the separately produced saved-check receipt is available.
    checked = read(CHECK)
    equal([checked["manifest_sha256"], checked["report_sha256"]],
          [EXPECTED_MANIFEST, EXPECTED_REPORT], "saved-check artifact bindings")
    equal(checked["source_sha256"], manifest["source_sha256"], "saved-check sources")
    equal(checked["counts"], census, "saved-check denominators")
    equal(checked["summary"], summary, "saved-check summary reconstruction")
    for flag in ("passed", "all_producer_outputs_exactly_equal", "all_conditional_outputs_exactly_equal",
                 "all_rule_regression_outputs_exactly_equal", "outer_copy_arithmetic_verified"):
        require(checked.get(flag) is True, "saved-check flag " + flag)
    equal([checked[field] for field in ("producer_reruns", "propagation_reruns", "detector_reruns", "oracle_searches")],
          [0, 0, 0, 0], "saved-check declared nonexecution")
    verify_bytes(manifest["source_sha256"], "final frozen source bytes")
    verify_bytes(manifest["input_sha256"], "final direct-input bytes")
    equal(file_hash(MANIFEST), EXPECTED_MANIFEST, "final manifest bytes")
    equal(file_hash(REPORT), EXPECTED_REPORT, "final report bytes")
    state_words = Counter(word for case in rules for word in case["document"]["states"].values())
    receipt = {"schema_version": 1, "version": "quaternary-triangle-saturation-owned-independent-saved-review-v1",
        "passed": True, "created_at_utc": datetime.now(timezone.utc).isoformat(),
        "review_script": str(Path(__file__).relative_to(ROOT)).replace("\\", "/"),
        "review_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "manifest_sha256": EXPECTED_MANIFEST, "report_sha256": EXPECTED_REPORT, "check_sha256": file_hash(CHECK),
        "source_count": 302, "preserved_source_count": 295, "new_source_count": 7,
        "all_frozen_source_bytes_unchanged": True, "input_count": 6,
        "input_sha256": manifest["input_sha256"], "all_direct_input_bytes_unchanged": True,
        "counts": census, "new_drawing_shards_checked": 537, "new_rule_shards_checked": 48,
        "new_shard_byte_hashes": {ref["path"]: ref["sha256"] for ref in new_refs},
        "all_unique_referenced_files_checked": len(REFERENCES),
        "all_new_shard_manifest_record_input_bindings_verified": True,
        "all_production_outputs_equal_to_original_prefilter_and_profile_archives": True,
        "all_conditional_outputs_equal_to_frozen_source_bodies": True,
        "all_rule_inputs_independently_reconstructed": True,
        "source_cases_sha256": digest(source), "rule_inputs_sha256": digest(expected_rules),
        "rule_state_word_counts": dict(sorted(state_words.items())),
        "all_rule_outputs_equal_to_saved_online_baselines": True,
        "all_rule_original_inputs_equal_declared_states_and_equalities": True,
        "local_copy_formulas_verified": {"old": "3*C+2*R", "owned": "3*C+R", "removed": "R"},
        "timed_call_result_hashes_checked": 4 * (len(production) + len(diagnostics)),
        "paired_timing_rows_checked": 2 * (len(production) + len(diagnostics)),
        "two_repetition_parity_ABBA_orders_verified": True,
        "production_and_diagnostic_timings_aggregated_separately": True,
        "summary": summary, "report_and_savedcheck_summaries_equal_independent_arithmetic": True,
        "execution": execution, "per_drawing": per_drawing,
        "project_module_imports": 0, "producer_runs": 0, "propagator_runs": 0, "detector_runs": 0,
        "oracle_searches": 0, "historical_clock_remeasurements": 0, "original_oracle_evidence_reaudits": 0,
        "scope": "Saved full-output equality, independently reconstructed literal rule premises, "
        "source/input/shard byte hashes and bindings, saved outer-copy counts, and recorded timing arithmetic. "
        "Timing hashes for repeated calls are recorded fingerprints, not independently saved full outputs "
        "for every timed call. No historical clock remeasurement or re-audit of original exact-oracle evidence. "
        "Rule regressions are conditional declarations, not a claim about actual reachable states, "
        "general safe commitments, mathematical completeness, or general speedup."}
    with DESTINATION.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(receipt, stream, ensure_ascii=False, indent=2, allow_nan=False)
        stream.write("\n")
    print(json.dumps({"passed": True, "review": str(DESTINATION.relative_to(ROOT)).replace("\\", "/"),
                      "summary": summary, "timed_hashes": receipt["timed_call_result_hashes_checked"]},
                     ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
