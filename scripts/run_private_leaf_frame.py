"""Freeze and produce the double-frame Havel example. No coloring oracle here.

One geometry, two independent raw starts. The plan stores the exact input,
and index creation requires two closed and successfully re-read shards.
"""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from fourcolor.level_sides import level_metadata
from fourcolor.whole_lines import build_whole_lines
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.quaternary_geometry_adapter import adapt_geometry
from scripts.validate_quaternary_scoped_nogoods import (
    canonical, read_report, require, same, write_new,
)

MANIFEST = ROOT / "outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz"
GRAPH = ROOT / "outputs/safe-commit-obstacle-path-protocol-2026-10-18.json"
PROTOCOL = ROOT / "docs/PRIVATE_LEAF_FRAME_PROTOCOL-2026-12-23.md"
DEFAULT = ROOT / "outputs/private-leaf-frame-2026-12-23"
MODES = ("on", "off")


def checksum(path):
    """Use raw file bytes for bindings, including the gzip headers."""
    return sha256(path.read_bytes()).hexdigest()


def reference(path):
    """Publish only portable repository-relative references."""
    return {"path": path.resolve().relative_to(ROOT).as_posix(), "sha256": checksum(path)}


def artifact(prefix, part):
    """Keep every production attempt separate from prior reports."""
    return prefix.parent / (prefix.name + "." + part + (".json.gz" if part in MODES else ".json"))


def inventory(drawing_report):
    """Bind the previous 357 files, new sources and actual map certificate."""
    expected = read_report(MANIFEST)["source_sha256"]
    require(len(expected) == 357, "unexpected parent manifest")
    for name, digest in expected.items():
        require(checksum(ROOT / name) == digest, "frozen source changed: " + name)
    for path in (MANIFEST, GRAPH, PROTOCOL, Path(__file__).resolve(), drawing_report,
                 ROOT / "scripts/private_leaf_drawing.py", ROOT / "web/engine.js",
                 ROOT / "scripts/restart-geometry.mjs"):
        ref = reference(path)
        expected[ref["path"]] = ref["sha256"]
    return expected


def prepare(drawing_report):
    """Rebuild the drawing, identify the actual frame darts and check all labels."""
    from scripts.private_leaf_drawing import drawing
    sources = inventory(drawing_report)
    certificate = read_report(drawing_report)
    require(certificate["status"] == "passed" and len(certificate["prefixes"]) == 72,
            "drawing audit incomplete")
    mapping = certificate["mapping"]
    original = read_report(GRAPH)["raw"]
    same(sorted(mapping), sorted(original["sides"]), "graph labels")
    doc = drawing()
    plain = adapt_geometry(doc)
    geometry = plain["geometry"]
    model = build_whole_lines(geometry)
    levels = level_metadata(model)
    require(all(info["level"] is None for k, info in levels.items() if k != "frame"),
            "an internal mother has a rooted level")
    # A virtual connector may round a subdivision point. Only the extremum
    # and connectedness of the carrier enter the proof. Retain discrepancies.
    rounded = {}
    for line in model.lines:
        if line["id"] == "frame":
            continue
        p, q = line["endpoints"]
        for span in line["spans"]:
            edge = geometry["edges"][span["edge"]]
            for end in ("a", "b"):
                x, y = geometry["vertices"][edge[end]]
                require(min((p[1], p[0]), (q[1], q[0])) <= (y, x), "extremum violated")
                if (x-p[0])*(q[1]-p[1]) != (y-p[1])*(q[0]-p[0]):
                    rounded[str(edge[end])] = {"point": [x, y], "mother": line["id"]}
    first = next(line for line in model.lines if line["id"] == "frame")["spans"][0]["dart"]
    exterior, inner = ["S" + str(model.plane_map.face_of_dart[d]) for d in (first, first ^ 1)]
    same([exterior, inner], [mapping["p_u1"], mapping["u1"]], "oriented double anchor")
    adapted = adapt_geometry(doc, anchors={exterior: 1, inner: 2})
    same(adapted["geometry"], geometry, "geometry changed with anchors")
    audit, edges = audit_geometry(geometry, adapted)
    raw = adapted["contact_document"]
    sides = raw["sides"]
    same(sorted(mapping.values()), sorted(sides), "global face bijection")
    expected = sorted(sorted(sides.index(mapping[line[k]]) for k in ("left", "right"))
                      for line in original["lines"])
    same([list(e) for e in edges], expected, "entire Havel graph")
    require(audit["passed"] and len(edges) == 42 and len(sides) == 32, "map size or audit")
    return {"version": "private-leaf-double-frame-v1", "sources": sources,
            "drawing_report": reference(drawing_report), "seed": None, "modes": list(MODES),
            "step_limit": 89, "soft_seconds_per_mode": 1800, "first_dart": first,
            "mapping": mapping, "geometry_audit": audit, "unranked_extrema_checked": len(levels)-1,
            "noncollinear_subdivision_points": rounded,
            "adapted": adapted, "raw_sha256": sha256(canonical(raw).encode()).hexdigest()}


def load_plan(prefix):
    """Invalidate the run if the drawing, inputs or bound source bytes drift."""
    plan = read_report(artifact(prefix, "plan"))
    same(plan, prepare(ROOT / plan["drawing_report"]["path"]), "plan reconstruction")
    return plan


def produce(prefix, mode, plan):
    """Archive the complete structural record, even on a soft deadline overrun."""
    from scripts.quaternary_nogood_ablation import solve_ablation
    adapted = plan["adapted"]
    dest = artifact(prefix, mode)
    require(not dest.exists(), "production shard already exists")
    start = monotonic()
    record = solve_ablation(adapted["contact_document"], geometry=adapted["geometry"],
                            adapted=adapted, step_limit=plan["step_limit"], mode=mode)
    elapsed = monotonic() - start
    shard = {"plan": reference(artifact(prefix, "plan")), "seconds": elapsed, "result": record,
             "status": "saved" if elapsed <= plan["soft_seconds_per_mode"] else "unknown"}
    write_new(dest, shard)
    same(read_report(dest), shard, "producer readback")
    require(shard["status"] == "saved", "producer soft deadline, incomplete")
    print(mode, round(elapsed, 3), reference(dest))


def make_index(prefix, plan):
    """Check both full shards before opening the offline verification stage."""
    bindings = {"plan": reference(artifact(prefix, "plan")), "shards": {}}
    for mode in plan["modes"]:
        path = artifact(prefix, mode)
        saved = read_report(path)
        same(saved["plan"], bindings["plan"], "wrong producer plan")
        require(saved["status"] == "saved" and saved["result"]["mode"] == mode
                and 0 <= saved["seconds"] <= plan["soft_seconds_per_mode"], "incomplete mode")
        bindings["shards"][mode] = reference(path)
    return bindings


def main():
    """Use distinct invocations so offline checks cannot influence the producer."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", *MODES, "index"))
    parser.add_argument("--prefix", type=Path, default=DEFAULT)
    parser.add_argument("--drawing-report", type=Path,
                        default=ROOT / "outputs/private-leaf-drawing-2026-12-23.json")
    args = parser.parse_args()
    prefix = args.prefix.resolve()
    if args.stage == "prepare":
        write_new(artifact(prefix, "plan"), prepare(args.drawing_report.resolve()))
        print(reference(artifact(prefix, "plan")))
        return
    plan = load_plan(prefix)
    if args.stage == "index":
        index = make_index(prefix, plan)
        path = artifact(prefix, "index")
        write_new(path, index)
        same(read_report(path), index, "index readback")
        print(reference(path))
    else:
        produce(prefix, args.stage, plan)


if __name__ == "__main__":
    main()
