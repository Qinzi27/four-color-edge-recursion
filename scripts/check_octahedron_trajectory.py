"""Offline check of every saved octahedron run, phase and decision.

This independent support computation visits faces in the original raw order.
It never uses a domain or a relation from the program being measured to prune
the search. A separate exact DFS certificate is verified for every premise.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.run_octahedron_trajectory import (
    STEM, digest, freeze, path, read_report, reference, require, same, write_new,
)

K = (1, 2, 3, 4)
PAIRS = tuple(product(K, repeat=2))


def archived(stem):
    """Require the complete, ordered archive and reconstruct all raw geometries."""
    index_file = path(stem, "index.json")
    index = read_report(index_file)
    plan_file = path(stem, "plan.json.gz")
    same(index["plan"], reference(plan_file), "changed plan")
    plan = read_report(plan_file)
    same(plan, freeze(), "inputs do not reconstruct")
    refs = [reference(path(stem, "runs") / f"{i:02}.json.gz") for i in range(30)]
    same(index["runs"], refs, "incomplete or changed producer archive")
    require(len(plan["cases"]) == 30 and index["seconds"] <= plan["soft_seconds"],
            "incomplete production")
    return plan, index, reference(index_file)


class Enumeration:
    """Direct raw-edge enumeration. Bit i in a mask represents one complete word."""

    def __init__(self, raw, expected_edges):
        self.sides = raw["sides"]
        self.n = len(self.sides)
        self.edges = sorted({tuple(sorted((self.sides.index(e["left"]), self.sides.index(e["right"]))))
                             for e in raw["lines"] if e["kind"] == "separator" and e["left"] != e["right"]})
        same([list(e) for e in self.edges], expected_edges, "edge set mismatch")
        earlier = [[i for i, j in self.edges if j == k] for k in range(self.n)]
        pins = raw["anchors"]
        require(self.n-len(pins) <= 10 and not raw["states"], "unexpected initial problem")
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

    def project(self, pins):
        """Return solution count and exact supports including transposes and diagonal."""
        live = (1 << self.count) - 1
        for literal in pins.items():
            live &= self.masks[literal]
        unary = {v: [a for a in K if live & self.masks[v, a]] for v in self.sides}
        binary = [[sum(1 << (4*(a-1)+b-1) for a, b in PAIRS
                       if live & self.masks[v, a] & self.masks[w, b])
                   for w in self.sides] for v in self.sides]
        return live.bit_count(), unary, binary


def compare(sides, obj, pins, projection):
    """Compare both directions. Count each distinct-vertex color pair only once."""
    count, unary, binary = projection
    matrix = obj["relations"] if "relations" in obj else obj["closure"]["relations"]
    domains = obj["domains"]
    evidence = {"status": obj["status"], "matrix_sha256": digest(matrix),
                "passive": {v: d[0] for v, d in zip(sides, domains) if len(d) == 1 and v not in pins}}
    if obj["status"] == "conflict":
        require(count == 0, "conflict despite full witness")
        return {**evidence, "logical_empty": True}
    require(len(matrix) == len(domains) == len(sides), "wrong domain or matrix size")
    delta = {"missing_unary": 0, "extra_unary": 0, "missing_pairs": 0, "extra_pairs": 0}
    for i, v in enumerate(sides):
        require(len(matrix[i]) == len(sides), "wrong matrix row length")
        same(matrix[i][i], sum(1 << (5*(a-1)) for a in domains[i]), "diagonal mismatch")
        delta["missing_unary"] += len(set(unary[v])-set(domains[i]))
        delta["extra_unary"] += len(set(domains[i])-set(unary[v]))
        for j in range(i+1, len(sides)):
            m, t = matrix[i][j], binary[i][j]
            require(0 <= m < 65536, "invalid mask")
            same(matrix[j][i], sum(1 << (4*(b-1)+a-1) for a, b in PAIRS
                                   if m & (1 << (4*(a-1)+b-1))), "transpose mismatch")
            delta["missing_pairs"] += (t & ~m).bit_count()
            delta["extra_pairs"] += (m & ~t).bit_count()
            if m != t and "first_pair_gap" not in evidence:
                evidence["first_pair_gap"] = [v, sides[j], m, t]
    return {**evidence, **delta, "exact": matrix == binary and not any(delta.values())}


def audit_case(plan, row, shard, deadline):
    """Separate actual commits from hypothetical probes, trials and passive names."""
    from scripts.check_quaternary_nogood_ablation import audit_ablation
    require(shard["id"] == row["id"] and shard["input_sha256"] == digest(row), "shard mismatch")
    run, adapted = shard["result"], row["adapted"]
    raw = adapted["contact_document"]
    replay = audit_ablation(run, raw, geometry=adapted["geometry"], adapted=adapted)
    require(replay["passed"] and replay["mode"] == row["mode"] and
            run["step_limit"] == plan["step_limit"], "saved replay mismatch")
    atlas = Enumeration(raw, row["edges"])
    initial = raw["anchors"]
    report = {k: row[k] for k in ("id", "mode", "strokes", "extra")}
    report.update(replay=replay, producer_seconds=shard["seconds"], anchors=initial,
                  sides=atlas.sides, edge_count=len(atlas.edges), premises=[], phases=[],
                  events=[], first_loss=None, rejections=0, choices_with_excess=0)
    cache = {}

    def phase(label, pins, obj):
        """Keep full DFS evidence once per distinct premise, including probes."""
        deadline()
        key = tuple(sorted(pins.items()))
        if key not in cache:
            fixed = {atlas.sides.index(v): c for v, c in key}
            result = solve_exact(atlas.n, atlas.edges, fixed, node_limit=plan["node_limit"])
            checked = verify_exact_result(atlas.n, atlas.edges, fixed, result)
            if result["status"] == "unknown":
                raise TimeoutError("DFS incomplete")
            support = atlas.project(pins)
            require(checked["conclusive"] and (result["status"] == "sat") == (support[0] > 0),
                    "two independent searches disagree")
            n = len(cache)
            cache[key] = n, support
            report["premises"].append({"id": n, "pins": pins, "solutions": support[0],
                                       "true_domains": support[1], "true_matrix_sha256": digest(support[2]),
                                       "dfs": result, "verification": checked})
        n, support = cache[key]
        receipt = compare(atlas.sides, obj, pins, support)
        report["phases"].append({"label": label, "premise": n, **receipt})
        return n

    phase("base", initial, run["base"]["outcome"])
    require(atlas.count > 0, "unexpected unsatisfiable initialization")
    for i, probe in enumerate(run["probes"]):
        trial = dict(probe["pair"])
        require(len(trial) == 2 and not initial.keys() & trial.keys(), "bad probe pins")
        phase(f"probe-{i+1}", {**initial, **trial}, probe["trial_outcome"])
    current = phase("closed", initial, run["closure"])
    first = run["first_step"]
    events = ([] if first["kind"] == "terminal" else [first]) + run["chain"]["events"]
    commits = {}
    for i, event in enumerate(events, 1):
        same(event["commitments_before"], commits, "ledger gap")
        v, c = event["literal"]
        pins = {**initial, **commits}
        candidates = event["selection"]["candidate_order"]
        require(v not in pins and c == min(candidates), "invalid decision")
        before = report["premises"][current]
        supported = before["true_domains"][v]
        report["choices_with_excess"] += int(bool(set(candidates)-set(supported)))
        trial = phase(f"trial-{i}", {**pins, v: c}, event["trial"])
        if event["kind"] == "commit":
            commits[v] = c
        else:
            report["rejections"] += 1
            require(report["premises"][trial]["solutions"] == 0, "rejected genuine support")
        same(event["commitments_after"], commits, "changed ledger")
        after = phase(f"after-{i}", {**initial, **commits}, event["after"])
        lost = before["solutions"] > 0 and report["premises"][after]["solutions"] == 0
        report["events"].append({"step": i, "kind": event["kind"], "literal": [v, c],
                                 "selection": event["selection"], "supported_before": supported,
                                 "before": current, "trial": trial, "after": after, "lost": lost,
                                 "claim": event["extension_claim"]})
        if lost and report["first_loss"] is None:
            report["first_loss"] = {"step": i, "witness": current, "unsat_tree": after}
        current = after
    final = run["chain"]["final_state"]
    same(final["commitments"], commits, "terminal ledger mismatch")
    phase("final", {**initial, **commits}, final)
    report["final_status"] = final["status"]
    if final["status"] == "solved":
        require(all(len(d) == 1 for d in final["domains"]), "non-singleton terminal")
        colors = [d[0] for d in final["domains"]]
        require(all(colors[i] != colors[j] for i, j in atlas.edges)
                and all(colors[atlas.sides.index(v)] == c for v, c in {**initial, **commits}.items()),
                "invalid final assignment")
        report["final_colors"] = dict(zip(atlas.sides, colors))
    report["exact_matrices"] = sum(p.get("exact", False) for p in report["phases"])
    return report


def main():
    """Freeze verifier identifiers before querying and check all archive bytes twice."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stem", type=Path, default=STEM)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    stem = args.stem.resolve()
    out = args.output or path(stem, "check.json")
    require(not out.exists(), "choose a fresh output")
    started = monotonic()
    plan, index, ref = archived(stem)
    files = [Path(__file__), ROOT / "scripts/exact_extendibility_oracle.py",
             ROOT / "scripts/check_quaternary_nogood_ablation.py"]
    binding = {"index": ref, "sources": [reference(f) for f in files]}
    write_new(out.with_suffix(".binding.json"), binding)
    report = {**binding, "oracle_feedback": False, "seed": None, "mapping": plan["mapping"],
              "producer_seconds": index["seconds"], "status": "pending", "cases": []}

    def deadline():
        """A time overrun is never a pass or an unsatisfiability certificate."""
        if monotonic()-started > plan["soft_seconds"]:
            raise TimeoutError("offline deadline")

    try:
        for row, source in zip(plan["cases"], index["runs"]):
            case = audit_case(plan, row, read_report(ROOT / source["path"]), deadline)
            report["cases"].append(case)
            print(case["id"], len(case["events"]), case["exact_matrices"], len(case["phases"]), flush=True)
        require(archived(stem)[2] == ref and [reference(f) for f in files] == binding["sources"],
                "changed evidence")
        deadline()
        report["status"] = "passed"
        for case in report["cases"]:
            if case["first_loss"] is not None or case["final_status"] != "solved":
                report["status"] = "loss_or_incomplete"
            if any(p.get("missing_unary") or p.get("missing_pairs") for p in case["phases"]):
                report["status"] = "support_lost"
            if case["strokes"] == 27 and case["exact_matrices"] != len(case["phases"]):
                report["status"] = "final_projection_gap"
    except (TimeoutError, MemoryError) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (AssertionError, ValueError) as exc:
        print("verification disagreement:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    report.update(seconds=monotonic()-started)
    write_new(out, report)
    same(read_report(out), report, "check readback")
    print(report["status"], reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
