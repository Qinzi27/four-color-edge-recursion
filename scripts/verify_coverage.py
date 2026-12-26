"""Seal contact-only reconstructions and counterfactual trials before verification."""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.run_octahedron_trajectory import (
    MANIFEST, checksum, digest, path, read_report, reference, require, write_new,
)

OUT = ROOT / "outputs"
DATE = "-2026-12-23"
STEM = OUT / ("automatic-coverage"+DATE)
COLORS = [1, 2, 3, 4]


def load_cases():
    """Verify archive identities and extract only the original premises and choices."""
    sources = read_report(MANIFEST)["source_sha256"].copy()
    rows = []

    def bind(file):
        """Keep only portable paths in the public record."""
        ref = reference(file)
        require(sources.setdefault(ref["path"], ref["sha256"]) == ref["sha256"], "archive drift")
        return file

    bind(MANIFEST)
    for name in ("automatic_blocks", "coverage_engine", "ternary_elimination", "verify_coverage",
                 "three_port_transfer", "rim_projection", "ternary_bag_join", "run_octahedron_trajectory",
                 "octahedron_drawing", "run_private_leaf_frame"):
        bind(ROOT / "scripts" / (name+".py"))
    bind(ROOT / "docs" / ("AUTOMATIC_COVERAGE_PROTOCOL"+DATE+".md"))
    for group in ("coverage-drawing", "barrier-decisions", "cofacial-star", "octahedron-trajectory"):
        base = OUT / (group+DATE)
        if group == "octahedron-trajectory":
            cases = read_report(bind(path(base, "plan.json.gz")))["cases"][:28]
            runs = [read_report(bind(path(base, f"runs/{i:02d}.json.gz"))) for i in range(28)]
        else:
            index = read_report(bind(path(base, "index.json")))
            for ref in index["files"]:
                require(reference(bind(ROOT / ref["path"])) == ref, "archive mismatch")
            cases = read_report(bind(path(base, "inputs.json.gz")))["cases"]
            runs = read_report(bind(path(base, "runs.json.gz")))
        for case, record in zip(cases, runs, strict=True):
            if case.get("control", "prefix") != "prefix":
                continue
            require(case["id"] == record["id"] and digest(case) == record["input_sha256"]
                    and case["audit"]["passed"] and case["mode"] == "off" and not case["extra"],
                    "unexpected run")
            run = record["result"]
            require(run["mode"] == "off" and not run["oracle_feedback_to_producer"], "solver drift")
            first = run["first_step"]
            events = [] if first["kind"] == "terminal" else [first]+run["chain"]["events"]
            ledger = [{**{k: e[k] for k in ("kind", "literal", "commitments_before", "commitments_after")},
                       "options": e["selection"]["candidate_order"]} for e in events]
            rows.append({"family": case.get("family", "octahedron"), "strokes": case["strokes"],
                         "source": group, "id": case["id"], "input_sha256": digest(case),
                         "raw": case["adapted"]["contact_document"], "edges": case["edges"],
                         "ledger": ledger, "stop": run["chain"]["stop_reason"]})
    require(len(rows) == 121, "prefix count")
    pent = read_report(bind(OUT / ("cofacial-pentagon"+DATE+".geometry.json.gz")))["data"]["final"]
    rows.append({"family": "pentagon", "strokes": len(pent["drawing"]["strokes"]), "source": "static",
                 "id": 0, "input_sha256": digest(pent), "raw": pent["contact_document"],
                 "edges": None, "ledger": [], "stop": None})
    for name, key in sources.items():
        require(checksum(ROOT / name) == key, "changed "+name)
    require(all(len(c["raw"]["sides"]) <= 13 and c["raw"]["anchors"] == {"S0": 1, "S1": 2}
                for c in rows), "size or anchor limit")
    return {"version": "automatic-coverage-v1", "sources": sources, "cases": rows,
            "seed": None, "soft_seconds": 600, "max_cut": 3, "state_limit": 50000,
            "selection_limit": 4096, "subset_limit": 4096}


def questions(c):
    """Generate unique hard premises in order, without looking at solver results."""
    todo = [{}]
    for event in c["ledger"]:
        v = event["literal"][0]
        todo.extend({**event["commitments_before"], v: a} for a in COLORS)
    if c["family"] == "truncation" and c["strokes"] in (13, 15):
        u, v = ("S4", "S5") if c["strokes"] == 13 else ("S6", "S7")
        todo.extend({u: a, v: b} for a, b in product(COLORS, repeat=2))
    if c["family"] == "barrier" and c["strokes"] == 30:
        triple = [("S2", 1), ("S10", 2), ("S12", 1)]
        todo.extend(dict(pair) for pair in combinations(triple, 2))
        todo.append(dict(triple))
    unique = {}
    for row in todo:
        unique[tuple(sorted(row.items()))] = row
    return list(unique.values())


def produce(plan, start):
    """Compute both paths, without importing any verifier or oracle."""
    from scripts.automatic_blocks import evaluate, recognize
    from scripts.coverage_engine import reduce_width
    results, controls = [], {}
    for c in plan["cases"]:
        begin = monotonic()
        p = recognize(c["raw"], plan["selection_limit"])
        cache, queries = {}, []
        for pins in questions(c):
            require(monotonic()-start < plan["soft_seconds"], "incomplete production")
            queries.append({"extra": pins, "strict": evaluate(p, pins, cache),
                            "width": reduce_width(p["data"], pins, max_cut=plan["max_cut"],
                                                  state_limit=plan["state_limit"],
                                                  subset_limit=plan["subset_limit"])})
        if c["family"] == "barrier" and c["strokes"] == 30:
            controls = {"selection": recognize(c["raw"], 0)["status"],
                        "subset": reduce_width(p["data"], subset_limit=0)["status"],
                        "order": reduce_width(p["data"], state_limit=0)["status"],
                        "no_cut": reduce_width(p["data"], max_cut=0)["status"]}
            raw = c["raw"]
            try:
                recognize(dict(raw, lines=[dict(raw["lines"][0], kind="bridge")]+raw["lines"][1:]))
            except ValueError:
                controls["wrong_bridge"] = "rejected"
        results.append({"input_sha256": c["input_sha256"], "recognition": p, "queries": queries,
                        "seconds": monotonic()-begin})
    return {"cases": results, "controls": controls}


def main():
    """Keep the predeclared manifest separate from the producer seal."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("plan", "produce"))
    ap.add_argument("--stem", type=Path, default=STEM)
    args = ap.parse_args()
    start = monotonic()
    file = path(args.stem, "plan.json.gz")
    plan = load_cases()
    if args.stage == "plan":
        require(monotonic()-start < 600, "incomplete plan")
        write_new(file, plan)
        print(len(plan["cases"]), sum(len(questions(c)) for c in plan["cases"]), reference(file))
        return
    require(plan == read_report(file), "changed manifest")
    result = produce(plan, start)
    output = path(args.stem, "producer.json.gz")
    write_new(output, result)
    require(monotonic()-start < 600, "incomplete seal")
    index = {"plan": reference(file), "producer": reference(output), "seconds": monotonic()-start}
    write_new(path(args.stem, "index.json"), index)
    print(index, result["controls"])


if __name__ == "__main__":
    main()
