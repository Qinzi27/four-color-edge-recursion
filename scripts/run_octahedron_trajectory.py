"""Freeze all construction prefixes, then archive the unmodified decision runs.

No offline search functions are invoked. Only the final two controls repeat
the final geometry. The historical geometry manifest constrains every prefix.
"""

from argparse import ArgumentParser
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.octahedron_drawing import digest, prefixes
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.run_private_leaf_frame import (
    MANIFEST, audit_geometry, build_whole_lines, checksum, read_report, reference,
    require, same, write_new,
)
from scripts.validate_global_restart import export_geometries


STEM = ROOT / "outputs/octahedron-trajectory-2026-12-23"
DRAWING = ROOT / "outputs/octahedron-drawing-2026-12-23.json"
GEOMETRY_PLAN = DRAWING.with_suffix(".plan.json")
PROTOCOL = ROOT / "docs/OCTAHEDRON_TRAJECTORY_PROTOCOL-2026-12-23.md"


def path(stem, suffix):
    """Resolve a file under a portable experiment stem."""
    return stem.parent / (stem.name + "." + suffix)


def freeze():
    """Check prior source bytes and reproduce the complete ordered raw input list."""
    sources = read_report(MANIFEST)["source_sha256"]
    require(len(sources) == 357, "old inventory size")
    drawing = read_report(DRAWING)
    old = read_report(GEOMETRY_PLAN)
    require(drawing["status"] == "passed" and drawing["plan_sha256"] == checksum(GEOMETRY_PLAN),
            "incomplete drawing certificate")
    for name, value in old["sources"].items():
        require(sources.get(name, value) == value, "source hash disagreement")
        sources[name] = value
    for name, value in sources.items():
        require(checksum(ROOT / name) == value, "changed frozen source " + name)
    for file in (MANIFEST, DRAWING, GEOMETRY_PLAN, PROTOCOL, Path(__file__)):
        ref = reference(file)
        sources[ref["path"]] = ref["sha256"]
    docs = prefixes()
    same([digest(d) for d in docs], old["prefix_sha256"], "drawing drift")
    exported = export_geometries([{"key": digest(d), "document": d} for d in docs])
    rows = []
    for n, mode, extra in ([(i, "off", False) for i in range(28)] +
                           [(27, "on", False), (27, "off", True)]):
        g = exported[n]["geometry"]
        require(digest(g) == drawing["prefixes"][n]["geometry_sha256"], "changed map")
        model = build_whole_lines(g)
        dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
        outer, inside = ["S" + str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(outer == "S" + str(g["outerFace"]) and outer != inside, "frame orientation")
        pins = {outer: 1, inside: 2}
        if extra:
            pins[drawing["mapping"]["p_h"]] = 2
        adapted = adapt_exported_geometry(g, anchors=pins, drawing=docs[n])
        geo, edges = audit_geometry(g, adapted)
        require(geo["passed"] and geo["faces"] <= 12, "geometry audit")
        rows.append({"id": len(rows), "strokes": n, "mode": mode, "extra": extra,
                     "adapted": adapted, "audit": geo, "edges": [list(e) for e in edges]})
    return {"version": "octahedron-frame-pair-check-v1", "seed": None, "sources": sources,
            "cases": rows, "step_limit": 29, "soft_seconds": 1800, "node_limit": 1000000,
            "mapping": drawing["mapping"]}


def producer(stem, plan):
    """Index only complete, byte-bound shards, with no online oracle calls."""
    from scripts.quaternary_nogood_ablation import solve_ablation
    started = monotonic()
    folder = path(stem, "runs")
    folder.mkdir(exist_ok=False)
    index = {"plan": reference(path(stem, "plan.json.gz")), "runs": []}
    for row in plan["cases"]:
        item = row["adapted"]
        clock = monotonic()
        result = solve_ablation(item["contact_document"], geometry=item["geometry"],
                                adapted=item, step_limit=plan["step_limit"], mode=row["mode"])
        record = {"id": row["id"], "seconds": monotonic()-clock,
                  "input_sha256": digest(row), "result": result}
        file = folder / f"{row['id']:02d}.json.gz"
        write_new(file, record)
        same(read_report(file), record, "structural readback")
        index["runs"].append(reference(file))
        print(row["id"], row["mode"], round(record["seconds"], 3), flush=True)
        if monotonic()-started > plan["soft_seconds"]:
            raise TimeoutError("incomplete, no offline check permitted")
    index["seconds"] = monotonic()-started
    file = path(stem, "index.json")
    write_new(file, index)
    same(read_report(file), index, "index readback")
    print(reference(file))


def main():
    """Prepare or execute once. A new stem is mandatory for another attempt."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "run"))
    parser.add_argument("--stem", type=Path, default=STEM)
    args = parser.parse_args()
    stem = args.stem.resolve()
    file = path(stem, "plan.json.gz")
    if args.stage == "prepare":
        write_new(file, freeze())
        print(reference(file))
    else:
        plan = read_report(file)
        same(plan, freeze(), "plan reconstruction")
        producer(stem, plan)


if __name__ == "__main__":
    main()
