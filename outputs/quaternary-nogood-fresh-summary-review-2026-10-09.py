"""Supplementary standard-library review of saved fresh-run statistics.

This post-freeze script is NOT one of the 350 mathematical sources. It checks
artifact bytes, complete accounting, direct final colorings and saved SAT
witnesses. It never imports project modules, executes a coloring producer or
oracle, or reproves an UNSAT certificate. Its local comparisons are descriptive
and are not a complete no-nogood ablation or a new mathematical validation.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
import gzip
from hashlib import sha256
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
STEM = "outputs/quaternary-nogood-fresh"
DATE = "2026-10-09"
VERSION = "quaternary-nogood-fresh-supplementary-summary-v1"
FORMAL_VERSION = "quaternary-nogood-fresh-finite-audit-v1"
SUM_FIELDS = ("pair_probes", "learned", "inconclusive", "first_step_new_events", "chain_new_events",
              "new_events", "new_commits", "new_rejections", "actual_prefix_obligations", "obligations",
              "oracle_queries", "failed_obligations", "unknown_obligations", "unary_deletion_obligations",
              "binary_deletion_obligations", "initial_deletion_obligations", "verified_unsat_deletions",
              "unsound_deletions", "retained_witnesses")


def require(condition, message):
    """Keep every descriptive-integrity check active under python -O."""
    if not condition:
        raise ValueError(message)


def canonical(value):
    """Preserve JSON types and reject nonfinite numeric metadata."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def same(actual, expected, message):
    """Compare complete values rather than Python's bool/int aliases."""
    require(canonical(actual) == canonical(expected), message)


def semantic_hash(value):
    """Match the existing artifact's canonical JSON content hash."""
    return sha256(canonical(value).encode("utf-8")).hexdigest()


def checksum(path):
    """Check actual bytes without changing newline or gzip representations."""
    return sha256(path.read_bytes()).hexdigest()


def local_path(name):
    """Confine reads and writes to this repository and publish relative paths."""
    path = (ROOT / name).resolve()
    path.relative_to(ROOT.resolve())
    return path


def reference(path):
    """Create a portable exact-byte reference."""
    return {"path": path.relative_to(ROOT.resolve()).as_posix(), "sha256": checksum(path)}


def read_json(path):
    """Read ordinary or gzip JSON without importing any project reader."""
    content = path.read_bytes()
    if path.suffix == ".gz":
        content = gzip.decompress(content)
    return json.loads(content.decode("utf-8"))


def bound_reference(ref):
    """Require the complete referenced artifact before exposing its content."""
    require(type(ref) is dict and set(ref) == {"path", "sha256"}, "reference fields")
    path = local_path(ref["path"])
    same(checksum(path), ref["sha256"], "artifact byte mismatch")
    return read_json(path)


def histogram(values):
    """Return deterministic JSON counters without merging unrelated scopes."""
    return {str(key): value for key, value in sorted(Counter(values).items(), key=lambda item: str(item[0]))}


def matrix_difference(old, new):
    """Count unary and unordered binary deletions; no logical proof is attempted."""
    n = len(old)
    require(len(new) == n and all(len(row) == n for row in old + new), "matrix dimension mismatch")
    unary = binary = 0
    for i in range(n):
        for j in range(n):
            require(type(old[i][j]) is int and type(new[i][j]) is int
                    and 0 <= old[i][j] <= 65535 and 0 <= new[i][j] <= 65535, "invalid mask")
            require(new[i][j] & ~old[i][j] == 0, "new matrix adds a relation")
            removed = old[i][j] & ~new[i][j]
            if i == j:
                unary += sum(bool(removed & (1 << (5 * c))) for c in range(4))
            elif i < j:
                binary += removed.bit_count()
    return {"unary": unary, "binary": binary}


def valid_coloring(raw, colors, additional=None):
    """Directly inspect raw separators and anchors; bridges impose no inequality."""
    names = raw["sides"]
    if len(colors) != len(names) or any(type(c) is not int or not 1 <= c <= 4 for c in colors):
        return False
    mapping = dict(zip(names, colors))
    fixed = dict(raw.get("anchors", {}))
    for side, color in (additional or {}).items():
        if side not in mapping or type(color) is not int or not 1 <= color <= 4:
            return False
        if side in fixed and fixed[side] != color:
            return False
        fixed[side] = color
    return (all(mapping[side] == color for side, color in fixed.items())
            and all(edge["kind"] == "bridge" or mapping[edge["left"]] != mapping[edge["right"]]
                    for edge in raw["lines"]))


def retained(matrix, domains, colors):
    """Read every directed saved relation, not just the diagonal candidates."""
    return (all(c in domains[i] for i, c in enumerate(colors))
            and all(matrix[i][j] & (1 << (4 * (a - 1) + b - 1))
                    for i, a in enumerate(colors) for j, b in enumerate(colors)))


def events(result):
    """Enumerate actual fresh decisions in chronological, not query-index, order."""
    if result is None or result["first_step"] is None:
        return []
    found = []
    if result["first_step"]["kind"] != "terminal":
        found.append(("first_step", None, result["first_step"]))
    found.extend(("chain", i, event) for i, event in enumerate(result["chain"]["events"]))
    return found


def actual_states(result):
    """Expose all saved actual states, including repeated after/before observations."""
    if result is None:
        return []
    base = result["base"]["outcome"]
    states = [("initial", None, "initial", base["relations"], base["domains"])]
    first = result["first_step"]
    if first is None:
        return states
    closed = result["closure"]
    states.append(("first_step", None, "before", closed["closure"]["relations"], closed["domains"]))
    if first["kind"] != "terminal":
        states.append(("first_step", None, "after", first["after"]["closure"]["relations"], first["after"]["domains"]))
    current = result["chain"]["initial_state"]
    states.append(("chain", None, "initial", current["relations"], current["domains"]))
    for i, event in enumerate(result["chain"]["events"]):
        states.append(("chain", i, "before", current["relations"], current["domains"]))
        current = {"relations": event["after"]["closure"]["relations"], "domains": event["after"]["domains"]}
        states.append(("chain", i, "after", current["relations"], current["domains"]))
    return states


def phase_commitments(result, obligation):
    """Reconstruct actual or explicitly conditional premises independently of query IDs."""
    namespace, index, phase = (obligation[k] for k in ("namespace", "event_index", "phase"))
    if namespace == "initial":
        require(index is None and phase == "initial", "initial obligation identity")
        return {}
    require(result is not None, "noninitial obligation without saved result")
    if namespace == "chain" and index is None:
        require(phase == "initial", "chain initial obligation identity")
        return result["chain"]["initial_state"]["commitments"]
    require(namespace in ("first_step", "chain"), "unknown obligation namespace")
    event = result["first_step"] if namespace == "first_step" else result["chain"]["events"][index]
    require(namespace != "first_step" or index is None, "first-step local index differs")
    require(phase in ("before", "trial", "after"), "unknown event phase")
    if phase == "trial":
        return {**event["commitments_before"], event["literal"][0]: event["literal"][1]}
    return event["commitments_" + phase]


def review_case(row, saved, audit, node_limit, compare_summary=True):
    """Recompute descriptive accounting and directly check saved color witnesses.

    UNSAT/UNKNOWN statuses are read as saved labels only. The official proof
    checker remains necessary to justify every inference and UNSAT certificate.
    """
    same([saved["id"], saved["input_sha256"], audit["id"]],
         [row["id"], semantic_hash(row), row["id"]], "case identities")
    result, raw = saved["result"], row["raw"]
    if result is not None and "scope" in result["base"]:
        # This is a source identity check, not a replay of the inference rules.
        same(result["base"]["scope"]["original_input"], raw, "fresh raw source differs")
        for field in ("geometry", "adapted"):
            same(result["base"]["scope"][field], row[field], "fresh " + field + " source differs")
    records, obligations = audit["oracle_records"], audit["obligations"]
    require(len({canonical(r["anchors"]) for r in records}) == len(records), "within-case queries were not deduplicated")
    names = raw["sides"] if raw is not None else []
    positions = {name: i for i, name in enumerate(names)}
    for record in records:
        query = record["anchors"]
        require(all(type(p) is list and len(p) == 2 and type(p[0]) is int and 0 <= p[0] < len(names)
                    and type(p[1]) is int and 1 <= p[1] <= 4 for p in query), "invalid exact-query literal")
        same(query, [[i, c] for i, c in sorted(dict(query).items())], "query is not uniquely sorted")
        exact = record["result"]
        require(exact["status"] in ("sat", "unsat", "unknown"), "unknown exact status label")
        same(exact["node_limit"], node_limit, "saved exact node budget")
        if exact["status"] == "sat":
            require(valid_coloring(raw, exact["witness"], {names[i]: c for i, c in query}), "invalid saved raw SAT witness")
    local_map, actual = {}, {}
    for obligation in obligations:
        qi = obligation["oracle_index"]
        require(type(qi) is int and 0 <= qi < len(records), "obligation query index")
        require(type(obligation["local_oracle_index"]) is int and obligation["local_oracle_index"] >= 0, "local query index")
        key = (obligation["namespace"], obligation["local_oracle_index"])
        require(key not in local_map or local_map[key] == qi, "local/global query map inconsistent")
        local_map[key] = qi
        commitments = phase_commitments(result, obligation)
        fixed = {positions[s]: c for s, c in raw.get("anchors", {}).items()}
        for side, color in list(commitments.items()) + obligation["literals"]:
            index = positions[side]
            require(index not in fixed or fixed[index] == color, "query changes an actual anchor")
            fixed[index] = color
        same(records[qi]["anchors"], [[i, c] for i, c in sorted(fixed.items())], "query contains different raw premises")
        same(obligation["status"], records[qi]["result"]["status"], "obligation exact label mismatch")
        same(obligation["expected"], "sat" if obligation["kind"] == "extendibility" else "unsat", "expected status label")
        if obligation["kind"] == "extendibility":
            identity = (obligation["namespace"], obligation["event_index"], obligation["phase"])
            require(identity not in actual, "duplicate actual-prefix obligation")
            actual[identity] = obligation
    require({o["oracle_index"] for o in obligations} == set(range(len(records))), "unreferenced saved exact query")
    # Per-group counts reuse a query once inside that group. The groups overlap,
    # so their sums are deliberately not presented as a global unique count.
    query_groups = {}
    for obligation in obligations:
        group = "/".join(obligation[k] for k in ("namespace", "phase", "kind"))
        query_groups.setdefault(group, set()).add(obligation["oracle_index"])
    grouped_queries = {group: histogram(records[i]["result"]["status"] for i in sorted(indices))
                       for group, indices in sorted(query_groups.items())}
    steps = []
    for number, (namespace, index, event) in enumerate(events(result)):
        before, after = actual[namespace, index, "before"], actual[namespace, index, "after"]
        reject = next((o for o in obligations if o["kind"] == "rejection"
                       and (o["namespace"], o["event_index"]) == (namespace, index)), None)
        steps.append({"step_index": number, "namespace": namespace, "event_index": index, "kind": event["kind"],
                      "literal": deepcopy(event["literal"]), "before_status": before["status"], "after_status": after["status"],
                      "before_oracle_index": before["oracle_index"], "after_oracle_index": after["oracle_index"],
                      "rejection_status": reject["status"] if reject else None,
                      "rejection_oracle_index": reject["oracle_index"] if reject else None,
                      "lost_extendibility": before["status"] == "sat" and after["status"] == "unsat"})
    same(audit["steps"], steps, "chronological event statistics")
    witnesses = []
    for namespace, index, phase, matrix, domains in actual_states(result):
        item = actual[namespace, index, phase]
        exact = records[item["oracle_index"]]["result"]
        kept = retained(matrix, domains, exact["witness"]) if exact["status"] == "sat" else None
        witnesses.append({"namespace": namespace, "event_index": index, "phase": phase,
                          "oracle_index": item["oracle_index"], "retained": kept})
    same(audit["witnesses"], witnesses, "saved full-matrix witness statistics")
    joint = []
    for namespace, index, event in events(result):
        for phase in ("trial", "after"):
            stage = event[phase]
            counts = matrix_difference(stage["structural_outcome"]["relations"], stage["closure"]["relations"])
            joint.append({"phase": phase, **counts, "namespace": namespace, "event_index": index,
                          "relations_identical": canonical(stage["structural_outcome"]["relations"]) == canonical(stage["closure"]["relations"]),
                          "domains_identical": canonical(stage["structural_outcome"]["domains"]) == canonical(stage["domains"])})
    initial = result["base"]["outcome"]["status"] if result is not None else "not-run"
    final = (result["chain"]["final_state"]["status"] if result["chain"] is not None else "conflict") if result is not None else "not-run"
    first = result["first_step"] if result is not None else None
    learned = [p for p in result["probes"] if p["status"] == "learned"] if result is not None else []
    if result is not None and result["closure"] is not None:
        same(result["closure"]["records"], learned, "learned subset differs from saved closure")
    deleted = [o for o in obligations if o["kind"] in ("unary", "pair")]
    failed = sum(o["status"] != "unknown" and o["status"] != o["expected"] for o in obligations)
    unknown = sum(o["status"] == "unknown" for o in obligations)
    initial_exact = actual["initial", None, "initial"]["status"] if actual else "not-run"
    prefix_passed = result is not None and failed == 0 and unknown == 0 and all(w["retained"] is True for w in witnesses)
    reason = (result["chain"]["stop_reason"] if result["chain"] is not None else "initial-conflict") if result is not None else saved["status"]
    summary = {"id": row["id"], "input_status": row["status"], "producer_status": saved["status"], "reason": saved["reason"],
               "initial_status": initial, "initial_exact_status": initial_exact, "final_status": final, "stop_reason": reason,
               "pair_probes": len(result["probes"]) if result is not None else 0, "learned": len(learned),
               "inconclusive": sum(p["status"] == "inconclusive" for p in result["probes"]) if result is not None else 0,
               "truncated": result["selection"]["truncated"] if result is not None else False,
               "first_step_kind": first["kind"] if first is not None else None,
               "first_step_new_events": int(first is not None and first["kind"] != "terminal"),
               "chain_new_events": len(result["chain"]["events"]) if result is not None and result["chain"] is not None else 0,
               "new_events": len(steps), "new_commits": sum(s["kind"] == "commit" for s in steps),
               "new_rejections": sum(s["kind"] == "reject" for s in steps), "completed": final == "solved",
               "initial_unsound_conflict": initial == "conflict" and initial_exact == "sat",
               "actual_prefix_obligations": len(actual), "obligations": len(obligations), "oracle_queries": len(records),
               "failed_obligations": failed, "unknown_obligations": unknown,
               "unary_deletion_obligations": sum(o["kind"] == "unary" for o in deleted),
               "binary_deletion_obligations": sum(o["kind"] == "pair" for o in deleted),
               "initial_deletion_obligations": sum(o["namespace"] == "initial" for o in deleted),
               "verified_unsat_deletions": sum(o["status"] == "unsat" for o in deleted),
               "unsound_deletions": sum(o["status"] == "sat" for o in deleted),
               "retained_witnesses": sum(w["retained"] is True for w in witnesses),
               "first_lost_extendibility": next((deepcopy(s) for s in steps if s["lost_extendibility"]), None),
               "joint_information": joint, "prefix_audit_passed": prefix_passed, "passed": prefix_passed and final == "solved"}
    if compare_summary:
        same(audit["summary"], summary, "official per-case summary differs")
    final_colors, final_valid = None, None
    if final == "solved":
        state = result["chain"]["final_state"]
        require(all(len(d) == 1 for d in state["domains"]), "solved state not singleton")
        colors = [d[0] for d in state["domains"]]
        final_valid = valid_coloring(raw, colors, state["commitments"])
        require(final_valid and retained(state["relations"], state["domains"], colors), "invalid final coloring")
        final_colors = dict(zip(names, colors))
    difference = None
    if result is not None and result["closure"] is not None:
        difference = matrix_difference(result["base"]["outcome"]["relations"], result["closure"]["closure"]["relations"])
    predicted, first_literal = None, deepcopy(first["literal"]) if first is not None else None
    if result is not None and result["selection"]["next_side"] is not None:
        side = result["selection"]["next_side"]
        predicted = [side, min(result["base"]["outcome"]["domains"][names.index(side)])]
    comparison = ("unchanged" if predicted == first_literal and predicted is not None else
                  "no-active-selection" if predicted is None and first_literal is None else
                  "became-terminal" if first_literal is None else "changed")
    details = {"id": row["id"], "drawing_key": row.get("input", {}).get("key"),
               "final_status": final, "final_colors": final_colors, "final_coloring_valid": final_valid,
               "color_count": len(set(final_colors.values())) if final_colors is not None else None,
               "events": len(steps), "commits": summary["new_commits"], "rejections": summary["new_rejections"],
               "learned": len(learned), "initial_base_to_closure": difference,
               "initial_minimum_literal": predicted, "fresh_first_literal": first_literal,
               "local_first_literal_comparison": comparison,
               "obligation_breakdown": histogram((o["namespace"] + "/" + o["phase"] + "/" + o["kind"] + "/" + o["status"]) for o in obligations),
               "query_status_counts": histogram(r["result"]["status"] for r in records),
               "unique_queries_by_obligation_group": grouped_queries,
               "raw_sat_witnesses_checked": sum(r["result"]["status"] == "sat" for r in records)}
    return summary, details


def summarize(rows):
    """Reconstruct the formal aggregate exactly; the saved labels are not new proofs."""
    out = {key: sum(r[key] for r in rows) for key in SUM_FIELDS}
    out.update(cases=len(rows), input_errors=sum(r["input_status"] != "ready" for r in rows),
               producer_errors=sum(r["producer_status"] == "producer_error" for r in rows),
               truncated_cases=sum(bool(r["truncated"]) for r in rows), completed_cases=sum(r["completed"] for r in rows),
               initial_unsound_conflicts=sum(r["initial_unsound_conflict"] for r in rows),
               cases_with_lost_extendibility=sum(r["first_lost_extendibility"] is not None for r in rows),
               first_lost_extendibility=next(({"id": r["id"], **r["first_lost_extendibility"]} for r in rows
                                              if r["first_lost_extendibility"] is not None), None),
               prefix_audits_passed=bool(rows) and all(r["prefix_audit_passed"] for r in rows),
               passed=bool(rows) and all(r["passed"] for r in rows), oracle_feedback=False)
    for field in ("initial_status", "initial_exact_status", "final_status", "stop_reason"):
        out[field + "_counts"] = histogram(r[field] for r in rows)
    out["joint_information"] = {namespace: {phase: {kind: sum(item[kind] for r in rows for item in r["joint_information"]
        if item["namespace"] == namespace and item["phase"] == phase) for kind in ("unary", "binary")}
        for phase in ("trial", "after")} for namespace in ("first_step", "chain")}
    out["joint_stages"] = sum(len(r["joint_information"]) for r in rows)
    out["joint_relations_identical"] = sum(item["relations_identical"] for r in rows for item in r["joint_information"])
    out["joint_domains_identical"] = sum(item["domains_identical"] for r in rows for item in r["joint_information"])
    return out


def run(manifest_name, report_name, output_name):
    """Inspect the complete saved run once, then exclusively create the review."""
    manifest_path, report_path, output_path = map(local_path, (manifest_name, report_name, output_name))
    require(not output_path.exists(), "supplementary output already exists")
    manifest_ref, report_ref = reference(manifest_path), reference(report_path)
    manifest, report = read_json(manifest_path), read_json(report_path)
    same([manifest["version"], report["version"]], [FORMAL_VERSION, FORMAL_VERSION], "formal artifact versions")
    source = manifest["source_sha256"]
    require(len(source) == 350, "expected exactly 350 frozen sources")
    for name, expected in source.items():
        same(checksum(local_path(name)), expected, "frozen source byte mismatch: " + name)
    prior_hashes = manifest["population"]["overlap"]["input_sha256"]
    for name, expected in prior_hashes.items():
        same(checksum(local_path(name)), expected, "prior-input byte mismatch: " + name)
    same(report["manifest_sha256"], checksum(manifest_path), "report manifest binding")
    same(report["status"], "complete", "formal run is not complete")
    same(manifest["population_sha256"], semantic_hash(manifest["population"]), "population digest")
    producer = bound_reference(report["producer"])
    same(producer["version"], FORMAL_VERSION, "producer index version")
    same([producer["manifest_sha256"], producer["status"], producer["oracle_calls_before_checkpoint"], producer["oracle_feedback"]],
         [checksum(manifest_path), "complete", 0, False], "producer barrier binding")
    cases, refs, audits = manifest["population"]["cases"], producer["checkpoints"], report["audits"]
    same([len(cases), len(refs), len(audits), producer["cases"]], [84, 84, 84, 84], "complete 84-case coverage")
    require(len({r["id"] for r in cases}) == 84 and len({r["path"] for r in refs}) == 84, "duplicate case/shard")
    summaries, details = [], []
    for row, ref, audit in zip(cases, refs, audits):
        summary, detail = review_case(row, bound_reference(ref), audit, manifest["resources"]["oracle_node_limit"])
        summaries.append(summary)
        details.append(detail)
    aggregate = summarize(summaries)
    same([report["summary"], report["passed"]], [aggregate, aggregate["passed"]], "official aggregate summary differs")
    same([producer["new_events"], producer["pair_probes"]], [aggregate["new_events"], aggregate["pair_probes"]], "producer totals")
    full_stages = aggregate["joint_stages"]
    grouped_totals = {}
    for detail in details:
        for group, counts in detail["unique_queries_by_obligation_group"].items():
            grouped_totals.setdefault(group, Counter()).update(counts)
    descriptive = {"final_color_count_distribution": histogram(d["color_count"] for d in details),
                   "event_count_distribution": histogram(d["events"] for d in details),
                   "commit_count_distribution": histogram(d["commits"] for d in details),
                   "rejection_count_distribution": histogram(d["rejections"] for d in details),
                   "local_first_literal_comparisons": histogram(d["local_first_literal_comparison"] for d in details),
                   "learned_cases": [{k: d[k] for k in ("id", "learned", "initial_base_to_closure")} for d in details if d["learned"]],
                   "initial_base_to_closure": {kind: sum(d["initial_base_to_closure"][kind] for d in details
                        if d["initial_base_to_closure"] is not None) for kind in ("unary", "binary")},
                   "raw_final_colorings_checked": sum(d["final_coloring_valid"] is True for d in details),
                   "raw_saved_sat_witnesses_checked": sum(d["raw_sat_witnesses_checked"] for d in details),
                   "query_status_counts_sum_per_case": dict(sorted(sum((Counter(d["query_status_counts"]) for d in details), Counter()).items())),
                   "unique_queries_by_obligation_group_sum_per_case": {group: dict(sorted(counts.items()))
                        for group, counts in sorted(grouped_totals.items())},
                   "obligation_breakdown": dict(sorted(sum((Counter(d["obligation_breakdown"]) for d in details), Counter()).items())),
                   "joint_relation_equality_fraction": aggregate["joint_relations_identical"] / full_stages if full_stages else None,
                   "joint_domain_equality_fraction": aggregate["joint_domains_identical"] / full_stages if full_stages else None}
    artifact_hashes = {"manifest": manifest_ref, "report": report_ref,
                       "producer_index": report["producer"], "producer_shards": refs,
                       "prior_input_sha256": prior_hashes}
    output = {"version": VERSION, "generated_at_utc": datetime.now(timezone.utc).isoformat(),
              "supplementary_script": reference(Path(__file__).resolve()), "included_in_frozen_sources": False,
              "frozen_source_count": 350, "source_sha256": source, "artifact_hashes": artifact_hashes,
              "descriptive_integrity_checked": True, "official_summary_recomputed": aggregate,
              "descriptive": descriptive, "cases": details,
              "limitations": ["No project imports, production calls, or new exact searches.",
                              "UNSAT certificates are not reproved; their saved labels are only counted and cross-referenced.",
                              "Queries are deduplicated within each case only, never across drawings.",
                              "Unique-query group counts overlap across namespace/phase/kind groups and are not additive overall.",
                              "First-literal and structural comparisons are local post-hoc descriptions, not a complete ablation.",
                              "This post-freeze summary is not a new mathematical passing claim."]}
    # Recheck source and artifact bytes after reading all large shards.
    for name, expected in source.items():
        same(checksum(local_path(name)), expected, "source drift during summary")
    for name, expected in prior_hashes.items():
        same(checksum(local_path(name)), expected, "prior-input drift during summary")
    for ref in [artifact_hashes["manifest"], artifact_hashes["report"], artifact_hashes["producer_index"], *refs]:
        same(checksum(local_path(ref["path"])), ref["sha256"], "artifact drift during summary")
    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(json.dumps(output, ensure_ascii=False, indent=2, allow_nan=False) + "\n")
    return {"output": output_path.relative_to(ROOT.resolve()).as_posix(), "cases": len(details), **descriptive}


def self_test():
    """Exercise small manual objects only; never read the formal report or run a solver."""
    raw = {"sides": ["A", "B"], "anchors": {"A": 1},
           "lines": [{"left": "A", "right": "B", "kind": "separator"},
                     {"left": "B", "right": "B", "kind": "bridge"}]}
    require(valid_coloring(raw, [1, 2]), "manual valid raw coloring")
    require(not valid_coloring(raw, [1, 1]) and not valid_coloring(raw, [2, 1]), "manual invalid raw coloring")
    require(not valid_coloring(raw, [True, 2]), "literal color type")
    require(not valid_coloring(raw, [2, 1], {"A": 2}), "additional commitments cannot replace original anchors")
    matrix = [[1, 2], [16, 32]]
    require(retained(matrix, [[1], [2]], [1, 2]), "manual pair retention")
    require(not retained([[1, 0], [0, 32]], [[1], [2]], [1, 2]), "joint loss despite unchanged domains")
    old = [[33825, 65535], [65535, 33825]]
    new = deepcopy(old)
    new[0][0] &= ~1
    new[0][1] &= ~2
    new[1][0] &= ~16
    same(matrix_difference(old, new), {"unary": 1, "binary": 1}, "manual deletion counts")
    try:
        matrix_difference(new, old)
    except ValueError:
        pass
    else:
        raise ValueError("expansion was not rejected")
    fake = {"first_step": {"kind": "commit", "literal": ["A", 1]},
            "chain": {"events": [{"kind": "reject", "literal": ["B", 1]},
                                 {"kind": "commit", "literal": ["B", 2]}]}}
    same([(ns, i, e["kind"]) for ns, i, e in events(fake)],
         [("first_step", None, "commit"), ("chain", 0, "reject"), ("chain", 1, "commit")], "chronology")
    same(events(None), [], "failed case event absence")
    same(histogram([2, 2, 3, 4]), {"2": 2, "3": 1, "4": 1}, "descriptive histogram")
    # A complete terminal manual case tests namespace merging, witness counts,
    # per-case summaries and their strict saved reconstruction without search.
    one = {"sides": ["A"], "anchors": {"A": 1}, "lines": []}
    state = {"document": one, "relations": [[1]], "domains": [[1]], "status": "solved", "commitments": {}}
    first = {"kind": "terminal", "literal": None, "commitments_before": {}, "commitments_after": {}}
    value = {"base": {"outcome": {"relations": [[1]], "domains": [[1]], "status": "solved"}},
             "probes": [], "closure": {"records": [], "closure": {"relations": [[1]]}, "domains": [[1]]},
             "selection": {"next_side": None, "truncated": False}, "first_step": first,
             "chain": {"initial_state": state, "final_state": state, "events": [], "stop_reason": "solved"}}
    row = {"id": "manual", "status": "ready", "reason": None, "raw": one}
    saved = {"id": "manual", "input_sha256": semantic_hash(row), "result": value, "status": "complete", "reason": None}
    obligations, witnesses = [], []
    for ns, phase in (("initial", "initial"), ("first_step", "before"), ("chain", "initial")):
        obligations.append({"kind": "extendibility", "namespace": ns, "event_index": None, "phase": phase,
                            "literals": [], "expected": "sat", "status": "sat", "local_oracle_index": 0, "oracle_index": 0})
        witnesses.append({"namespace": ns, "event_index": None, "phase": phase, "oracle_index": 0, "retained": True})
    audit = {"id": "manual", "oracle_records": [{"anchors": [[0, 1]],
             "result": {"status": "sat", "node_limit": 1, "witness": [1]}}],
             "obligations": obligations, "steps": [], "witnesses": witnesses}
    summary, detail = review_case(row, saved, audit, 1, compare_summary=False)
    audit["summary"] = summary
    review_case(row, saved, audit, 1)
    same([summary["oracle_queries"], summary["actual_prefix_obligations"], detail["color_count"]], [1, 3, 1], "terminal counters")
    same(detail["unique_queries_by_obligation_group"],
         {ns + "/" + phase + "/extendibility": {"sat": 1}
          for ns, phase in (("initial", "initial"), ("first_step", "before"), ("chain", "initial"))},
         "one query can appear in multiple nonadditive groups")
    altered = deepcopy(audit)
    altered["obligations"][1]["oracle_index"] = 1
    try:
        review_case(row, saved, altered, 1)
    except ValueError:
        pass
    else:
        raise ValueError("invalid query index was accepted")
    require(summarize([summary])["passed"] is True, "aggregate terminal reconstruction")
    return {"manual_checks": 15, "passed": True, "formal_report_read": False, "producer_calls": 0, "oracle_calls": 0}


def main():
    """Run manual controls or create exactly one supplementary saved-run summary."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", default=STEM + "-manifest-" + DATE + ".json.gz")
    parser.add_argument("--report", default=STEM + "-" + DATE + ".json.gz")
    parser.add_argument("--output", default=STEM + "-summary-review-" + DATE + ".json")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    print(json.dumps(self_test() if args.self_test else run(args.manifest, args.report, args.output),
                     ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
