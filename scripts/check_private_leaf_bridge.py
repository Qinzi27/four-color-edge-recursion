"""Check both tangent-map runs and the earlier 32 hypothetical pairs offline."""

from argparse import ArgumentParser
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.check_private_leaf_frame import (
    Support, check_matrix, solve_exact, verify_exact_result,
)
from scripts.check_quaternary_nogood_ablation import audit_ablation
from scripts.run_private_leaf_bridge import CASES, index, path
from scripts.run_private_leaf_frame import (
    DEFAULT, artifact, load_plan, make_index, read_report, reference, require, same, write_new,
)


class Evidence:
    """Only real separators and actual literals constrain the two exact checks."""

    def __init__(self, case, report, deadline):
        self.raw = case["adapted"]["contact_document"]
        self.atlas = Support(self.raw, case["mapping"])
        self.sides = self.raw["sides"]
        self.anchors = self.raw["anchors"]
        self.names = {v: k for k, v in case["mapping"].items()}
        self.deadline = deadline
        self.rows = report["premises"] = []
        report.update(anchors=self.anchors, sides=self.sides, phases=0)
        self.cache = {}
        self.report = report

    def phase(self, extra, state):
        """Unite original pins with the specified history, never with passive values."""
        if monotonic() > self.deadline:
            raise TimeoutError("offline budget")
        require(not self.anchors.keys() & extra.keys(), "anchor overwritten")
        pins = {**self.anchors, **extra}
        key = tuple(sorted(pins.items()))
        if key not in self.cache:
            fixed = {self.sides.index(v): c for v, c in pins.items()}
            found = solve_exact(32, self.atlas.edges, fixed, node_limit=1_000_000)
            verified = verify_exact_result(32, self.atlas.edges, fixed, found)
            row = {"id": len(self.rows), "pins": pins, "exact": found, "verification": verified}
            self.rows.append(row)
            if not verified["conclusive"]:
                raise TimeoutError("node limit")
            support = self.atlas.project(pins)
            require((found["status"] == "sat") == bool(support[0]), "exact checks disagree")
            row.update(solutions=support[0], true_domains=support[1])
            self.cache[key] = row["id"], support
        number, support = self.cache[key]
        matrix = state["relations"] if "relations" in state else state["closure"]["relations"]
        check = check_matrix(self.sides, support, matrix, state["domains"])
        passive = {self.names[v]: d[0] for v, d in zip(self.sides, state["domains"])
                   if len(d) == 1 and v not in pins}
        self.report["phases"] += 1
        return {"premise": number, "status": state["status"], "passive": passive, **check}


def trajectory(key, case, report, deadline):
    """Replay untrusted output before evaluating each distinct commitment prefix."""
    shard = read_report(path(key))
    adapted, run = case["adapted"], shard["result"]
    check = Evidence(case, report, deadline)
    report.update(seconds=shard["seconds"], first_loss=None, events=[],
                  replay=audit_ablation(run, check.raw, geometry=adapted["geometry"], adapted=adapted))
    report["initial"] = check.phase({}, run["base"]["outcome"])
    require(check.rows[0]["solutions"] > 0 and run["closure"] is not None, "bad initialization")
    current = report["closed"] = check.phase({}, run["closure"])
    first = run["first_step"]
    events = ([] if first["kind"] == "terminal" else [first]) + run["chain"]["events"]
    commits = {}
    for n, event in enumerate(events, 1):
        same(commits, event["commitments_before"], "missing earlier commitment")
        v, color = event["literal"]
        require(v not in commits and v not in check.anchors, "duplicate pin")
        before_id = current["premise"]
        trial = check.phase({**commits, v: color}, event["trial"])
        if event["kind"] == "commit":
            commits[v] = color
        else:
            require(not check.rows[trial["premise"]]["solutions"], "rejected legal color")
        same(commits, event["commitments_after"], "unexpected new commitment")
        current = check.phase(commits, event["after"])
        after_id = current["premise"]
        before = check.rows[before_id]
        lost = bool(before["solutions"]) and not check.rows[after_id]["solutions"]
        report["events"].append({"number": n, "kind": event["kind"], "selection": event["selection"],
                                 "literal": [check.names[v], color], "before": before_id,
                                 "true_support_before": before["true_domains"][v],
                                 "claim": event["extension_claim"], "trial": trial,
                                 "after": current, "lost": lost})
        if lost and report["first_loss"] is None:
            report["first_loss"] = {"number": n, "witness": before_id, "unsat_tree": after_id}
    final = run["chain"]["final_state"]
    report["status"] = final["status"]
    if final["status"] == "solved":
        colors = [d[0] for d in final["domains"]]
        require(all(len(d) == 1 for d in final["domains"]) and
                all(colors[a] != colors[b] for a, b in check.atlas.edges) and
                all(colors[check.sides.index(v)] == c for v, c in {**check.anchors, **commits}.items()),
                "final assignment does not extend raw pins")
        report["colors"] = {check.names[v]: c for v, c in zip(check.sides, colors)}


def check_old_probes(report, deadline):
    """Test every saved on-arm pair separately, using no learned information."""
    old = load_plan(DEFAULT)
    same(read_report(artifact(DEFAULT, "index")), make_index(DEFAULT, old), "old index")
    record = read_report(artifact(DEFAULT, "on"))["result"]
    check = Evidence(old, report, deadline)
    probes = report["initial_pairs"] = []
    same([p["pair"] for p in record["probes"]], record["selection"]["pairs"], "all selected pairs")
    require(len(record["probes"]) == 32, "initial pair count")
    for item in record["probes"]:
        extra = dict(item["pair"])
        require(len(extra) == 2, "incomplete pair")
        same(item["trial_document"]["anchors"], {**check.anchors, **extra}, "pair anchors")
        result = check.phase(extra, item["trial_outcome"])
        probes.append({"pair": item["pair"], "claim": item["status"], **result})
        if item["status"] == "learned":
            require(not check.rows[result["premise"]]["solutions"], "false refutation")


def main():
    """A missing, expired, or inconclusive check cannot be a successful run."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=path("check"))
    out = parser.parse_args().output
    require(not out.exists(), "use a fresh output file")
    start = monotonic()
    deadline = start + 1800
    saved = read_report(path("index"))
    same(saved, index(), "new producer barrier")
    inputs = read_report(path("inputs"))["inputs"]
    report = {"index": reference(path("index")), "checker": reference(Path(__file__)),
              "cases": {key: {} for key in CASES}, "old_on": {}, "oracle_feedback": False}
    try:
        for key in CASES:
            trajectory(key, inputs[key], report["cases"][key], deadline)
        check_old_probes(report["old_on"], deadline)
        same(saved, index(), "input changed during audit")
        if monotonic() > deadline:
            raise TimeoutError("whole budget")
        if any(case["first_loss"] for case in report["cases"].values()):
            report["status"] = "loss"
        elif any(case["status"] != "solved" for case in report["cases"].values()):
            report["status"] = "incomplete"
        else:
            report["status"] = "passed"
    except (TimeoutError, MemoryError) as error:
        report.update(status="unknown", reason=type(error).__name__)
    except (AssertionError, ValueError) as error:
        print("disagreement", error)
        report.update(status="disagreement", reason=type(error).__name__)
    report["seconds"] = monotonic()-start
    write_new(out, report)
    print(report["status"], reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
