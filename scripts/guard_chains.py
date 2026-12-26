"""Sealed controls: octahedra joined along triangles or by a single real edge.

Each copy of K_{2,2,2} has two opposite triangles. The surgery below glues
the next copy onto the outgoing triangle or attaches it by a bridge in
the simple *dual*. All such links are real inequalities. Also check one
previously sealed two-block map as a genuine online input.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.run_joint_guard import (
    OUT, DATE, digest, path, read_report, reference, require, write_new,
)

EXAMPLE = OUT/"multiblock-2026-12-23-v2.geometry.json.gz"


def chain(n, kind):
    """Build a simple planar abstract graph. No inferred drawing history."""
    verts, edges, prev = [], set(), None
    for j in range(n):
        left = prev if j and kind == "triangle" else [f"a{j}_{k}" for k in range(3)]
        right = [f"b{j}_{k}" for k in range(3)]
        current = left+right
        verts.extend(x for x in current if x not in verts)
        for i, k in combinations(range(6), 2):
            if i % 3 != k % 3:
                edges.add(tuple(sorted((current[i], current[k]))))
        if j and kind == "link":
            edges.add(tuple(sorted([prev[0], left[0]])))
        prev = right
    return {"sides": verts, "anchors": {}, "lines": [dict(id="e"+str(i), kind="separator", left=a, right=b)
            for i, (a, b) in enumerate(sorted(edges))]}


def freeze():
    """Bind the precise controls and inputs before any online evaluation."""
    a = read_report(EXAMPLE)["adapted"]
    rows = [dict(kind=t, n=n, split=True, raw=chain(n, t), geometry=None)
            for t in ("triangle", "link") for n in (1, 2, 3, 6, 12)]
    rows += [dict(kind="link", n=3, split=False, raw=chain(3, "link"), geometry=None),
             dict(kind="link", n=3, split=False, raw=chain(3, "link"), geometry=None,
                  state_limit=1000000),
             dict(kind="map", n=2, split=True, raw=a["contact_document"], geometry=a["geometry"])]
    source = [Path(__file__), EXAMPLE, ROOT/"docs"/("JOINT_GUARD_PROTOCOL"+DATE+".md"),
              OUT/"joint-guard-2026-12-23-r2.plan.json.gz"]
    source.extend(ROOT/"scripts"/(name+".py") for name in (
        "guard_decomposition", "joint_guard", "replay_guard", "check_joint_guard", "run_joint_guard",
        "ternary_elimination", "automatic_blocks", "check_guard_havel"))
    return dict(cases=rows, sources=[reference(f) for f in source], step_limit=80, max_cut=2,
                seconds=300, seed=None, oracle_visits=2000000)


def main():
    """Produce all runs, seal, then replay without reading any solved colors as hints."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("plan", "produce", "check"))
    ap.add_argument("--stem", type=Path, default=OUT/("guard-chains"+DATE+"-r2"))
    args = ap.parse_args()
    start = monotonic()
    plan = freeze()
    p, records, index, output = [path(args.stem, s) for s in
                                  ("plan.json.gz", "producer.json.gz", "index.json", "check.json")]
    if args.stage == "plan":
        write_new(p, plan)
        print(reference(p))
        return
    require(plan == read_report(p), "source drift")
    if args.stage == "produce":
        from scripts.joint_guard import solve
        runs = []
        for c in plan["cases"]:
            require(monotonic()-start < plan["seconds"], "incomplete run")
            r = solve(c["raw"], geometry=c["geometry"], step_limit=plan["step_limit"],
                      max_cut=plan["max_cut"], split=c["split"], state_limit=c.get("state_limit",50000))
            runs.append(dict(source=digest(c), result=r))
        write_new(records, runs)
        require(monotonic()-start < plan["seconds"], "incomplete seal")
        write_new(index, dict(plan=reference(p), producer=reference(records), seconds=monotonic()-start))
        return
    from scripts.check_joint_guard import oracle
    from scripts.replay_guard import verify_run
    seal = read_report(index)
    require(seal["plan"] == reference(p) and seal["producer"] == reference(records), "bad seal")
    summary = []
    for c, item in zip(plan["cases"], read_report(records), strict=True):
        require(item["source"] == digest(c), "input drift")
        n, t = c["n"], c["kind"]
        test, visits = oracle(c["raw"], plan["oracle_visits"]) if n <= 2 else (None, None)
        r = item["result"]
        require(r["plan"]["limits"]["split"] == c["split"] and r["plan"]["limits"]["max_cut"] == 2,
                "policy drift")
        data = verify_run(c["raw"], c["geometry"], r, test)
        if not c["split"]:
            budget = c.get("state_limit", 50000)
            require(data["status"] == "unknown" and not r["steps"]
                    and r["plan"]["limits"]["state_limit"] == budget, "unsafe cutoff")
            if data["reason"] == "order-limit":
                require(r["plan"]["states"] == budget, "unverified interruption")
            else:
                require(data["reason"] == "outside-local-cut-budget"
                        and r["plan"]["subsets"] == 172, "improper global shortcut")
            data.update(state_limit=budget, states=r["plan"]["states"], subsets=r["plan"]["subsets"])
        else:
            expected = 1408 if t == "map" else 24*4**n if t == "triangle" else 96*72**(n-1)
            require(data["status"] == "solved" and data["counts"][0] == expected, "closed form")
        summary.append(dict(kind=t, modules=n, faces=len(c["raw"]["sides"]), visits=visits,
                            cells=r["plan"]["cells"], split=c["split"], **data))
        print(t, n, data["status"], data.get("counts", [None])[0], data.get("commits"),
              data.get("max_separator"), r["plan"]["cells"])
        require(monotonic()-start < plan["seconds"], "incomplete audit")
    write_new(output, dict(status="passed", index=reference(index), cases=summary, seconds=monotonic()-start))


if __name__ == "__main__":
    main()
