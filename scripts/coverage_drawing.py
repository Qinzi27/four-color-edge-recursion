"""Freeze two real drawings and independently verify every prefix.

The first drawing has two degree-two exterior regions. In the second a
trivalent primal corner is cut off to create one degree-three region.
No terminal decomposition or oracle value enters the decision producer.
"""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.cofacial_star import (
    adapt_exported_geometry, audit_geometry, build_whole_lines, check_segments,
    counts, cycle, digest, drawing, manifest as parent_manifest, path, read_report,
    reference, require, same, shore_pair, write_new,
)

DEFAULT = ROOT / "outputs/coverage-drawing-2026-12-23"
PROTOCOL = ROOT / "docs/COVERAGE_DRAWING_PROTOCOL-2026-12-23.md"
TIPS = [(400, 190), (500, 190), (580, 250), (580, 350)]


def drawings():
    """Build ordered, uncolored geometry. The rays to the old F stop before F."""
    cube = drawing()
    (u, v, w, z) = TIPS
    pockets = [(u, (450, 150)), ((450, 150), v),
               (w, (630, 300)), ((630, 300), z)]
    a, b, c, d = (160, 70), (740, 70), (740, 530), (160, 530)
    e, g, h = (320, 190), (580, 410), (320, 410)
    p, q, r = (540, 190), (620, 160), (580, 230)
    truncated = cycle([e, p, r, g, h])+[(p, q), (q, r), (a, e), (b, q), (c, g), (d, h)]

    def extend(length, lines):
        """Use the common template through length, with no inherited labels."""
        more = [{"a": list(x), "b": list(y)} for x, y in lines]
        return dict(cube, strokes=cube["strokes"][:length]+more)

    return {"pockets": extend(12, pockets), "truncation": extend(4, truncated)}


def manifest():
    """Bind frozen inputs, source bytes and the exact prefix order."""
    sources = parent_manifest()["sources"]
    for p in (PROTOCOL, Path(__file__)):
        item = reference(p)
        sources[item["path"]] = item["sha256"]
    docs = drawings()
    cases = [{"family": family, "strokes": n, "control": "prefix", "extra": {},
              "mode": "off", "input_sha256": digest(dict(doc, strokes=doc["strokes"][:n]))}
             for family, doc in docs.items() for n in range(len(doc["strokes"])+1)]
    for i, row in enumerate(cases):
        row["id"] = i
    require(len(cases) == 33, "prefix sequence length")
    return {"version": "coverage-drawing-v1", "seed": None, "sources": sources,
            "families": {f: {"drawing": d} for f, d in docs.items()}, "cases": cases,
            "soft_seconds": 600, "node_seconds": 60, "node_limit": 1000000,
            "step_limit": 20, "raw_limit": 4**7}


def hand(family, doc):
    """Split the two base edges at exactly the T-junctions already present."""
    n = len(doc["strokes"])
    lines = cycle([(0, 0), (900, 0), (900, 600), (0, 600)])
    for i, stroke in enumerate(doc["strokes"]):
        u, v = tuple(stroke["a"]), tuple(stroke["b"])
        cuts = []
        if family == "pockets" and i in (4, 5):
            start = 2*(i-4)
            cuts = TIPS[start:start+min(2, max(0, n-12-start))]
            for p in cuts:
                require(u < p < v and (p[0]-u[0])*(v[1]-u[1]) == (p[1]-u[1])*(v[0]-u[0]),
                        "incorrect pocket endpoint")
        lines.extend(zip([u]+cuts, cuts+[v]))
    check_segments(lines)
    return counts(lines)


def identify(family, data, outer, inner):
    """Recover regions from real incidence and verify the entire simple dual."""
    rows = data["atomic_edge_provenance"]
    names = {"p_r": outer, "r": inner}
    spec = [("r", x, i) for i, x in enumerate("abcd")]
    if family == "pockets":
        spec += [("c", "h", 6), ("a", "x", 12), ("b", "y", 14)]
        exterior = [("x", "a"), ("x", "h"), ("y", "b"), ("y", "h")]
    else:
        spec += [("a", "h", 4), ("h", "x", 5)]
        exterior = [("x", v) for v in "abh"]
    for known, name, index in spec:
        contact = shore_pair(rows, index)
        require(len(contact) == 2 and names[known] in contact, "missing known region")
        names[name], = contact-{names[known]}
    require(set(names.values()) == set(data["side_order"]) and len(set(names.values())) == len(names),
            "not a bijection")
    expected = [(x, y) for l, r in combinations(("rh", "ac", "bd"), 2) for x in l for y in r]
    expected += [("p_r", "r")] + exterior
    raw = {frozenset((e["left_side"], e["right_side"])) for e in rows}
    require(raw == {frozenset((names[x], names[y])) for x, y in expected}, "wrong true edges")
    return {"mapping": names, "simple_edges": expected, "geometry_sha256": digest(data["geometry"])}


def geometries(plan):
    """Export both histories, retaining repeated prefixes as independent rows."""
    batch = []
    for spec in plan["cases"]:
        doc = plan["families"][spec["family"]]["drawing"]
        part = dict(doc, strokes=doc["strokes"][:spec["strokes"]])
        require(digest(part) == spec["input_sha256"], "prefix changed")
        batch.append({"key": str(spec["id"]), "document": part})
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
        input=json.dumps({"cases": batch}), capture_output=True, text=True, encoding="utf-8",
        timeout=plan["node_seconds"], check=True)
    result = json.loads(proc.stdout)
    require(not result["coloring_performed"] and len(result["results"]) == 33, "bad export")
    cases, ident = [], {}
    for spec, src, item in zip(plan["cases"], batch, result["results"]):
        require(item["key"] == src["key"] and item["status"] == "geometry_ok"
                and not item["coloring_performed"], "geometry mismatch")
        g, doc = item["geometry"], src["document"]
        family, n = spec["family"], spec["strokes"]
        original = hand(family, doc)
        same(original, g["original"], "original counts")
        split, bridges = (([4, 8, 10, 11, 12, 14, 16], [9, 13, 15]) if family == "pockets"
                          else ([4, 9, 11, 13, 14, 15], [10, 12]))
        faces = original["edges"] - original["vertices"] + original["components"] + 1
        require(faces == len(g["faces"]) == 2+sum(i <= n for i in split), "unexpected split")
        model = build_whole_lines(g)
        dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
        outer, inner = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(outer == "S"+str(g["outerFace"]) and outer != inner, "frame orientation")
        data = adapt_exported_geometry(g, anchors={outer: 1, inner: 2}, drawing=doc)
        audit, edges = audit_geometry(g, data)
        require(audit["passed"] and audit["faces"] == faces, "geometry audit")
        if n in bridges:
            require(len(shore_pair(data["atomic_edge_provenance"], n-1)) == 1, "expected bridge")
        if n == split[-1]:
            ident[family] = identify(family, data, outer, inner)
        cases.append({**spec, "adapted": data, "audit": audit, "edges": [list(e) for e in edges]})
    return {"identities": ident, "cases": cases}


def produce(stem, plan, deadline):
    """Archive all raw input and unmodified off-mode decisions before checking."""
    from scripts.quaternary_nogood_ablation import solve_ablation
    inputs = geometries(plan)
    archive = path(stem, "inputs.json.gz")
    write_new(archive, inputs)
    same(read_report(archive), inputs, "adapted readback")
    print(reference(archive), flush=True)
    records = []
    for row in inputs["cases"]:
        deadline()
        data, begin = row["adapted"], monotonic()
        result = solve_ablation(data["contact_document"], geometry=data["geometry"], adapted=data,
                                step_limit=plan["step_limit"], mode="off")
        records.append({"id": row["id"], "seconds": monotonic()-begin, "input_sha256": digest(row),
                        "result": result})
    saved = path(stem, "runs.json.gz")
    write_new(saved, records)
    same(read_report(saved), records, "run readback")
    deadline()
    index = {"files": [reference(f) for f in (path(stem, "plan.json.gz"), archive, saved)],
             "cases": len(records), "seconds": sum(r["seconds"] for r in records)}
    require(index["cases"] == 33, "incomplete production")
    write_new(path(stem, "index.json"), index)
    print(index, flush=True)


def barrier(stem, plan):
    """Require a complete source and geometry replay before independent queries."""
    index = path(stem, "index.json")
    obj = read_report(index)
    paths = [path(stem, s) for s in ("plan.json.gz", "inputs.json.gz", "runs.json.gz")]
    same(obj["files"], [reference(f) for f in paths], "archive changed")
    geo, records = [read_report(p) for p in paths[1:]]
    require(obj["cases"] == len(geo["cases"]) == len(records) == 33, "wrong archive length")
    same(geo, geometries(plan), "geometry replay")
    for i, (row, record) in enumerate(zip(geo["cases"], records)):
        require(row["id"] == record["id"] == i and record["input_sha256"] == digest(row),
                "shard mismatch")
    return reference(index), geo, records


def verify(stem, plan, report, deadline):
    """Audit each decision and report projection gaps separately from losses."""
    from scripts.check_octahedron_trajectory import audit_case
    ref, geo, records = barrier(stem, plan)
    report.update(index=ref, identities=geo["identities"], cases=[], totals={})
    for row, record in zip(geo["cases"], records):
        deadline()
        case = audit_case(plan, row, record, deadline)
        case.update(family=row["family"], control=row["control"], geometry_audit=row["audit"],
                    original=row["adapted"]["geometry"]["original"])
        report["cases"].append(case)
    for family, expected in [("pockets", 96), ("truncation", 24)]:
        rows = [r for r in report["cases"] if r["family"] == family]
        report["totals"][family] = {
            "runs": len(rows), "seconds": sum(c["producer_seconds"] for c in rows),
            "initial_solution_counts": [c["premises"][0]["solutions"] for c in rows],
            "commits": sum(len(c["events"])-c["rejections"] for c in rows),
            "premises": sum(len(c["premises"]) for c in rows),
            "phases": sum(len(c["phases"]) for c in rows),
            "exact_phases": sum(c["exact_matrices"] for c in rows),
            "rejections": sum(c["rejections"] for c in rows),
            "first_losses": sum(c["first_loss"] is not None for c in rows)}
        require(rows[-1]["premises"][0]["solutions"] == expected, "marked final count")
    require(barrier(stem, plan)[0] == ref, "modified producer")
    same(manifest(), plan, "changed sources")
    deadline()
    for c in report["cases"]:
        require(not any(p.get("missing_pairs") or p.get("missing_unary") for p in c["phases"]),
                "true support lost")
        require(c["first_loss"] is None and c["final_status"] == "solved", "trajectory incomplete")


def main():
    """Run exactly one stage, retaining unknown or incomplete outcomes as such."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--stem", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    stem = args.stem.resolve()
    if args.output and args.stage != "check":
        parser.error("only check takes --output")
    start = monotonic()
    plan = manifest()

    def deadline():
        """Use the soft limit between calls to the frozen implementation."""
        if monotonic()-start > plan["soft_seconds"]:
            raise TimeoutError("soft budget")

    manifest_file = path(stem, "plan.json.gz")
    if args.stage == "prepare":
        deadline()
        write_new(manifest_file, plan)
        print(reference(manifest_file))
        return 0
    same(read_report(manifest_file), plan, "manifest drift")
    if args.stage == "produce":
        produce(stem, plan, deadline)
        return 0
    out = args.output or path(stem, "check.json")
    require(not out.exists(), "use a fresh report path")
    report = {"stage": args.stage, "status": "incomplete", "plan": reference(manifest_file),
              "seed": None, "oracle_feedback": False}
    try:
        verify(stem, plan, report, deadline)
        report["status"] = "passed"
    except (MemoryError, TimeoutError, subprocess.TimeoutExpired) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (ValueError, AssertionError) as exc:
        print("validation error:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    report["seconds"] = monotonic()-start
    write_new(out, report)
    same(read_report(out), report, "report readback")
    print(report["status"], report.get("totals"), reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
