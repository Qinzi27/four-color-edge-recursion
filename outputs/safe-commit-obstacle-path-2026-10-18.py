"""Freeze and replay an adversarial abstract path on the Havel leaf graph.

The graph and order are chosen from the separately saved structural obstacle.
This is development evidence, not held-out validation or a geometry-history run.
Both untouched on/off producers finish and are saved before raw-edge exact DFS.
"""

from __future__ import annotations

from copy import deepcopy
from datetime import datetime, timezone
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
DATE = "2026-10-18"
PREFIX = f"outputs/safe-commit-obstacle-path-{DATE}"
PROTOCOL = ROOT / f"outputs/safe-commit-obstacle-path-protocol-{DATE}.json"
PRIOR = ROOT / f"outputs/safe-commit-obstacle-exploration-protocol-{DATE}.json"
HELPER = ROOT / f"outputs/safe-commit-obstacle-explore-{DATE}.py"
spec = importlib.util.spec_from_file_location("frozen_obstacle_helpers", HELPER)
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)


def checksum(path):
    """Hash exact archived bytes, never an unbound filename."""
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def source_inventory():
    """Verify every 357 previous frozen source, then bind new experiment files."""
    manifest = ROOT / f"outputs/quaternary-nogood-ablation-manifest-{DATE}.json.gz"
    frozen = json.loads(gzip.decompress(manifest.read_bytes()))["source_sha256"]
    if len(frozen) != 357:
        raise ValueError("Expected 357 old frozen sources")
    for name, expected in frozen.items():
        if checksum(ROOT / name) != expected:
            raise ValueError("Old frozen source changed: " + name)
    extra = [HELPER, Path(__file__), PRIOR,
             ROOT / f"outputs/safe-commit-havel-source-{DATE}.pdf", manifest]
    return {**frozen, **{path.relative_to(ROOT).as_posix(): checksum(path) for path in extra}}


def construct():
    """Use the exact same graph, removing anchors and reordering its identities."""
    frozen = json.loads(PRIOR.read_text(encoding="utf-8"))
    old = frozen["construction"]
    raw = deepcopy(old["before"])
    core = old["core_vertices"]
    raw["sides"] = [*[f"p_{v}" for v in core if v != "u1"], "p_u1", *core]
    raw["anchors"] = {}
    return raw


def prepare():
    """Freeze the only input, order, mode order, resources, and audit targets."""
    raw = construct()
    helper.write_new(PROTOCOL, {
        "version": "safe-commit-havel-abstract-path-v1",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "development_relation": "Adversarial order designed from the saved single-candidate obstacle.",
        "scope": "Interface-supported abstract input-order schedule; no mother-peer geometric history.",
        "raw": raw, "raw_sha256": helper.digest(raw), "sources": source_inventory(),
        "old_source_count": 357,
        "same_graph_reference": {"path": PRIOR.relative_to(ROOT).as_posix(), "sha256": checksum(PRIOR)},
        "producer": "Unmodified scripts.quaternary_nogood_ablation.solve_ablation",
        "mode_order": ["on", "off"], "runs": 2, "chain_step_limit": 15,
        "maximum_events_per_run": 16, "initial_pair_cap": 32,
        "initialization": "Empty anchors; zero decisions/probes during initialization.",
        "random_seed": None, "geometry": None,
        "barrier": "Save/read back both complete outputs and their index before any exact query.",
        "offline_targets": "Raw initial graph and complete actual commitments before/after every commit.",
        "cache": "Identical raw edges, side identities and actual commitments only; across modes.",
        "oracle_feedback_to_producer": False, "old_colors_read_by_producer": False,
        "resource_limits": {"whole_soft_seconds": 1200, "exact_nodes_each": 1000000,
                            "exact_seconds_each_soft": 180,
                            "deadline_checks": "Between calls; no hard interruption inside one call."},
        "unknown_policy": "Resource exhaustion remains UNKNOWN/incomplete, never UNSAT or success.",
        "adaptive_retry_or_strategy_change": False,
    })
    print(json.dumps({"protocol": PROTOCOL.relative_to(ROOT).as_posix(),
                      "raw_sha256": helper.digest(raw), "sources": len(source_inventory())}))


def read_json(path):
    """Read only literal local artifacts created by this experiment."""
    data = Path(path).read_bytes()
    return json.loads(gzip.decompress(data) if str(path).endswith(".gz") else data)


def run():
    """Complete both production arms, then audit every saved real prefix."""
    start = time.monotonic()
    plan = read_json(PROTOCOL)
    if plan["sources"] != source_inventory() or plan["raw_sha256"] != helper.digest(construct()):
        raise ValueError("Source/input drift after freeze")
    raw, limits = plan["raw"], plan["resource_limits"]
    from scripts.quaternary_nogood_ablation import solve_ablation
    refs = []
    for mode in plan["mode_order"]:
        if time.monotonic() - start >= limits["whole_soft_seconds"]:
            raise TimeoutError("Whole limit before producer call; partial shards retained")
        called = time.monotonic()
        record = solve_ablation(raw, mode=mode, step_limit=plan["chain_step_limit"])
        path = ROOT / f"{PREFIX}-{mode}.json.gz"
        helper.write_new(path, record)
        if read_json(path) != record:
            raise ValueError("Producer artifact readback mismatch")
        refs.append({"mode": mode, "path": path.relative_to(ROOT).as_posix(),
                     "sha256": checksum(path), "seconds": time.monotonic() - called})
        print(json.dumps({"producer_saved": mode, "seconds": refs[-1]["seconds"]}), flush=True)
    index_path = ROOT / f"{PREFIX}-producer-index.json"
    index = {"protocol_sha256": checksum(PROTOCOL), "raw_sha256": plan["raw_sha256"],
             "records": refs, "all_producers_finished_before_exact": True}
    helper.write_new(index_path, index)
    if read_json(index_path) != index:
        raise ValueError("Producer index readback mismatch")

    cache, rows = {}, []

    def query(commitments):
        """Audit literal original edges plus real commitments; no derived input."""
        document = deepcopy(raw)
        document["anchors"] = deepcopy(commitments)
        key = helper.digest(document)
        if key not in cache:
            remaining = limits["whole_soft_seconds"] - (time.monotonic() - start)
            if remaining <= 0:
                result = {"status": "UNKNOWN", "reason": "whole time limit", "nodes": 0}
            else:
                result = helper.exact(document, limits["exact_nodes_each"],
                                      min(remaining, limits["exact_seconds_each_soft"]))
            cache[key] = {"raw_document": document, "result": result,
                          "certificate_verified": helper.verify_exact(document, result)}
        return key

    initial = query({})
    for ref in refs:
        if checksum(ROOT / ref["path"]) != ref["sha256"]:
            raise ValueError("Saved producer drift")
        result = read_json(ROOT / ref["path"])
        events = [result["first_step"], *result["chain"]["events"]]
        audits, first_loss = [], None
        for ordinal, event in enumerate(events, 1):
            before = query(event["commitments_before"])
            after = query(event["commitments_after"])
            lost = (event["kind"] == "commit" and cache[before]["result"]["status"] == "SAT"
                    and cache[after]["result"]["status"] == "UNSAT")
            item = {"ordinal": ordinal, "literal": event["literal"], "kind": event["kind"],
                    "before_query": before, "after_query": after,
                    "candidate_domain": event["selection"]["candidate_order"],
                    "trial_status": event["trial"]["status"],
                    "extension_claim": event["extension_claim"], "lost_extendibility": lost}
            audits.append(item)
            if lost and first_loss is None:
                first_loss = deepcopy(item)
        rows.append({"mode": ref["mode"], "initial_query": initial,
                     "probes": len(result["probes"]),
                     "learned": sum(p["status"] == "learned" for p in result["probes"]),
                     "events": audits, "first_lost_extendibility": first_loss,
                     "final_status": result["chain"]["final_state"]["status"],
                     "stop_reason": result["chain"]["stop_reason"]})
    output = {"protocol_sha256": checksum(PROTOCOL), "producer_index_sha256": checksum(index_path),
              "raw_sha256": plan["raw_sha256"], "rows": rows, "exact_cache": cache,
              "unique_exact_queries": len(cache),
              "all_exact_certificates_verified": all(x["certificate_verified"] for x in cache.values()),
              "sources_unchanged": plan["sources"] == source_inventory(),
              "barrier_passed": True, "oracle_feedback_to_producer": False,
              "abstract_schedule_actual_path": True, "geometric_schedule_counterexample": False,
              "whole_seconds": time.monotonic() - start}
    output["within_whole_soft_limit"] = output["whole_seconds"] <= limits["whole_soft_seconds"]
    path = ROOT / f"{PREFIX}-result.json"
    helper.write_new(path, output)
    print(json.dumps({"result": path.relative_to(ROOT).as_posix(), "queries": len(cache),
                      "verified": output["all_exact_certificates_verified"],
                      "first_loss": {r["mode"]: r["first_lost_extendibility"] for r in rows},
                      "seconds": output["whole_seconds"]}))


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ("prepare", "run"):
        raise SystemExit("usage: python this_script.py prepare|run")
    {"prepare": prepare, "run": run}[sys.argv[1]]()
