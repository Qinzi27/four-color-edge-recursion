"""Audit old and new trajectories after both archives close. No feedback to producers."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from copy import deepcopy
from functools import lru_cache
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.run_joint_guard import (
    OUT, DATE, HAVEL_OFF, cases, manifest, path, read_report, reference, write_new,
)
from scripts.replay_guard import graph, need, same, verify_run
from scripts.check_guard_havel import truth as havel
from scripts.check_quaternary_nogood_ablation import audit_ablation


def oracle(raw, limit):
    """DFS in raw face order with no reductions beyond previously assigned real edges."""
    names, edges, anchors = graph(raw)
    past = [[i for i, j in edges if j == k] for k in range(len(names))]
    words, visits = [], 0

    def search(word):
        """Reach each full word exactly once, respecting labelled colors."""
        nonlocal visits
        visits += 1
        need(visits <= limit, "incomplete enumeration")
        k = len(word)
        if k == len(names):
            words.append(word)
            return
        for a in [anchors[k]] if k in anchors else range(1, 5):
            if all(word[i] != a for i in past[k]):
                search(word+(a,))

    search(())

    def inspect(pins):
        """All color counts and all pairs, computed only from legal raw words."""
        checks = [(names.index(x), a) for x, a in pins.items()]
        counts, pairs, n = [[0]*4 for _ in names], [[0]*len(names) for _ in names], 0
        for word in words:
            if all(word[x] == a for x, a in checks):
                n += 1
                for i, a in enumerate(word):
                    counts[i][a-1] += 1
                    for j, b in enumerate(word):
                        pairs[i][j] |= 1 << (4*a+b-5)
        return dict(count=n, counts=counts, relations=pairs,
                    domains=[[a+1 for a, c in enumerate(row) if c] for row in counts])

    return inspect, visits


def old_trace(row, old, truth, paired):
    """Check each old persistent stage, always against its own current premise."""
    raw = row["raw"]
    rec = audit_ablation(old, raw, geometry=row["geometry"], adapted=row["adapted"])
    need(rec["mode"] == "off" and rec["passed"] and old["closure"], "unexpected initialization")
    first = old["first_step"]
    events = [] if first["kind"] == "terminal" else [first]+old["chain"]["events"]
    stages = [old["closure"]]+[e["after"] for e in events]
    report = {"status": rec["stop_reason"], "commits": rec["new_commits"], "rejects": rec["new_rejections"],
              "first_loss": None, "stages": [], "shared_states": 0, "same_choices": 0}
    pins = {}
    for k, stage in enumerate(stages):
        exact = truth(pins)
        extra, missing = [], 0
        ds = stage["domains"]
        mat = stage["closure"]["relations"]
        for i, (a, b) in enumerate(zip(mat, exact["relations"], strict=True)):
            for j in range(i+1, len(b)):
                mask = a[j] & ~b[j]
                if mask:
                    extra.append([i, j, mask])
                missing += (b[j] & ~a[j]).bit_count() + (exact["relations"][j][i] & ~mat[j][i]).bit_count()
        need(not missing and all(set(a) <= set(b) for a, b in zip(exact["domains"], ds, strict=True)),
             "unsound old deletion")
        unary = [[i, a] for i, d in enumerate(ds) for a in d if a not in exact["domains"][i]]
        saved = {"count": exact["count"], "extra_unary": unary, "extra_pairs": extra,
                 "extra_cells": sum(m.bit_count() for i, j, m in extra)}
        report["stages"].append(saved)
        match = paired.get(tuple(sorted(pins.items())))
        if match:
            report["shared_states"] += 1
        if k == len(events):
            if report["status"] == "solved":
                need(exact["count"] == 1 and exact["domains"] == ds, "baseline final")
            break
        event = events[k]
        same(event["commitments_before"], pins, "parent premise")
        x, a = event["literal"]
        i = raw["sides"].index(x)
        saved.update(literal=[x, a], old_options=event["selection"]["candidate_order"],
                     support=exact["domains"][i], branches=exact["counts"][i], kind=event["kind"])
        if event["kind"] == "commit":
            if match and match["choice"] == [x, a]:
                report["same_choices"] += 1
            pins[x] = a
            if exact["count"] and not exact["counts"][i][a-1] and report["first_loss"] is None:
                report["first_loss"] = {"step": k+1, "before": dict(event["commitments_before"]),
                                        "literal": [x, a], "trials": exact["counts"][i],
                                        "after_count": truth(pins)["count"]}
                need(not report["first_loss"]["after_count"], "lost branch evidence")
        else:
            need(event["kind"] == "reject" and not exact["counts"][i][a-1], "bad rejection")
        same(event["commitments_after"], pins, "next premise")
    return report


def corrupt(row, r):
    """Mutate one positive trace for each of the specified negative controls."""
    changes = {}
    for label in ("row_mass", "row_facts", "choice", "pairs", "counts", "pins", "witness", "layout"):
        bad = deepcopy(r)
        a = bad["steps"][0]
        p = a["projection"]
        msg = next(t[2][0] for t in p["delta"]["messages"] if t[2])
        if label == "row_mass":
            msg[1] += 1
        elif label == "row_facts":
            msg[2] ^= 1
        elif label == "choice":
            a["choice"][1] = 4
        elif label == "pairs":
            p["relations"][0][1] ^= 1
        elif label == "counts":
            p["counts"][0][0] += 1
        elif label == "pins":
            bad["steps"][1]["before"] = {}
        elif label == "layout":
            bad["plan"]["tree"].pop()
        else:
            bad["colors"]["S0"] = 3
        try:
            verify_run(row["raw"], row["geometry"], bad)
        except ValueError as e:
            changes[label] = str(e)
        else:
            raise ValueError("forged "+label)
    return changes


def main():
    """Bind sources, then verify and summarize each case separately."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--stem", type=Path, default=OUT/("joint-guard"+DATE+"-r2"))
    args = ap.parse_args()
    stem = args.stem
    start = monotonic()
    inputs = cases()
    plan = manifest(inputs)
    p = path(stem, "plan.json.gz")
    need(plan == read_report(p), "plan drift")
    seal = path(stem, "checker.json")
    write_new(seal, {"sources": [reference(f) for f in (Path(__file__), ROOT/"scripts/replay_guard.py",
               ROOT/"scripts/check_guard_havel.py")], "indexes": [reference(path(stem, k+".index.json"))
               for k in ("guard", "off")]})
    arms = {}
    for stage in ("off", "guard"):
        index = read_report(path(stem, stage+".index.json"))
        prod = path(stem, stage+".json.gz")
        need(index["plan"] == reference(p) and index["producer"] == reference(prod), "incorrect seal")
        arms[stage] = read_report(prod)
    baselines = list(arms["off"]["results"])
    for group in ("coverage-drawing", "barrier-decisions"):
        baselines.extend(read_report(OUT/(group+DATE+".runs.json.gz")))
    baselines.append(dict(input_sha256=inputs[-1]["input_sha256"], result=read_report(HAVEL_OFF),
                          seconds=None))
    summary = defaultdict(Counter)
    cases_out = []
    for i, (row, old, new) in enumerate(zip(inputs, baselines, arms["guard"]["results"], strict=True)):
        need(monotonic()-start < plan["seconds"], "incomplete")
        need(old["input_sha256"] == new["input_sha256"] == row["input_sha256"], "input drift")
        if row["group"] == "abstract":
            probe, visits = lambda p: havel(row["raw"], p), None
        else:
            probe, visits = oracle(row["raw"], plan["node_limit"])

        @lru_cache(None)
        def memo(t):
            """Memoization only inside the checker for one immutable graph."""
            return probe(dict(t))

        def truth(pins):
            """Index only by the ordered effective hard commitments."""
            return memo(tuple(sorted(pins.items())))

        r = new["result"]
        same({**r["plan"]["limits"], "step_limit": r["step_limit"]}, plan["limits"], "policy")
        b = verify_run(row["raw"], row["geometry"], r, truth)
        a = old_trace(row, old["result"], truth, {tuple(sorted(e["before"].items())): e for e in r["steps"]})
        answer = dict(family=row["family"], strokes=row["strokes"], guard=b, off=a, visits=visits,
                      guard_seconds=new["seconds"], off_seconds=old["seconds"])
        stats = summary[row["family"]]
        stats.update(cases=1, guard_solved=int(b["status"] == "solved"), guard_commits=b.get("commits", 0),
                     guard_unknown=int(b["status"] == "unknown"), off_commits=a["commits"],
                     off_solved=int(a["status"] == "solved"), off_rejects=a["rejects"],
                     same_choices=a["same_choices"], common_states=a["shared_states"],
                     off_losses=int(bool(a["first_loss"])), guard_seconds=new["seconds"],
                     off_seconds=old["seconds"] or 0, rebuilt=b.get("rebuilt", 0), reused=b.get("reused", 0),
                     guard_stages=len(r["steps"]), old_stages=len(a["stages"]))
        for stage in a["stages"]:
            if stage["count"]:
                stats.update(extra_unary=len(stage["extra_unary"]), extra_pair_cells=stage["extra_cells"],
                             inexact_stages=int(bool(stage["extra_cells"] or stage["extra_unary"])))
        cases_out.append(answer)
        if i == 137:
            controls = {}
            for name, control in arms["guard"]["controls"].items():
                expected = {**plan["limits"], name: 0}
                same({**control["plan"]["limits"], "step_limit": control["step_limit"]}, expected, "control")
                need(verify_run(row["raw"], row["geometry"], control, truth)["status"] == "unknown"
                     and not any(s["choice"] for s in control["steps"]), "unsafe cutoff")
                controls[name] = control["reason"]
            need(set(controls) == set(plan["controls"]), "control coverage")
            mutations = corrupt(row, r)
    need(monotonic()-start < plan["seconds"], "incomplete")
    report = dict(status="passed", checker=reference(seal), summary=dict(summary), cases=cases_out,
                  mutations=mutations, limits=controls, seconds=monotonic()-start)
    write_new(path(stem, "check.json"), report)
    print(report["summary"], report["seconds"])


if __name__ == "__main__":
    main()
