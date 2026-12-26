"""Run the predeclared tangent-leaf and dangling-edge pair with no oracle."""

import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import private_leaf_drawing as geom
from scripts.run_private_leaf_frame import (
    DEFAULT, artifact, audit_geometry, build_whole_lines, checksum, level_metadata,
    read_report, reference, require, same, write_new,
)
from scripts.quaternary_geometry_adapter import adapt_exported_geometry

PREFIX = ROOT / "outputs/private-leaf-bridge-2026-12-23"
CASES = ("A", "B")


def path(part):
    """Use a separate directory stem and compress the full production records."""
    suffix = ".json.gz" if part in CASES else ".json"
    return PREFIX.parent / (PREFIX.name + "." + part + suffix)


def plan():
    """Bind all input bytes and the earlier source list before geometry export."""
    old = read_report(artifact(DEFAULT, "plan"))
    files = dict(old["sources"])
    for name in files:
        require(files[name] == checksum(ROOT / name), "parent source drift")
    for file in [Path(__file__), ROOT / "docs/PRIVATE_LEAF_BRIDGE_PROTOCOL-2026-12-23.md",
                 artifact(DEFAULT, "plan"), artifact(DEFAULT, "index"), artifact(DEFAULT, "check"),
                 ROOT / "scripts/check_private_leaf_frame.py"]:
        ref = reference(file)
        files[ref["path"]] = ref["sha256"]
    doc = geom.drawing()
    u, a, b = [450, 60], [390, 82], [390, 92]
    doc["strokes"][35:38] = [{"a": x, "b": y} for x, y in ((u, a), (a, b), (b, u))]
    doc["strokes"].append({"a": u, "b": [420, 73]})
    return {"sources": files, "seed": None, "mode": "off", "step_limit": 89,
            "soft_seconds": 1800, "node_seconds": 60, "node_limit": 1_000_000,
            "drawing": doc, "cases": {"A": 71, "B": 72}, "drawing_sha256": geom.digest(doc)}


def final_case(doc, g, bridge):
    """Label the two final drawings from exactly the same separator sources."""
    model = build_whole_lines(g)
    levels = level_metadata(model)
    for line in model.lines:
        if line["id"] == "frame":
            continue
        require(levels[line["id"]]["level"] is None, "unexpected rooted line")
        top = min((y, x) for x, y in line["endpoints"])
        for span in line["spans"]:
            for end in ("a", "b"):
                x, y = g["vertices"][g["edges"][span["edge"]][end]]
                require((y, x) >= top, "extremum not attained at endpoint")
    dart = next(line for line in model.lines if line["id"] == "frame")["spans"][0]["dart"]
    anchors = {f"S{model.plane_map.face_of_dart[d]}": c for d, c in [(dart, 1), (dart ^ 1, 2)]}
    adapted = adapt_exported_geometry(g, anchors=anchors, drawing=doc)
    audit, edges = audit_geometry(g, adapted)
    rows = adapted["atomic_edge_provenance"]
    separators = [e for e in rows if e["left_side"] != e["right_side"]]
    labels = geom.identify({**adapted, "atomic_edge_provenance": separators})
    mapping = labels["mapping"]
    same(anchors, {mapping["p_u1"]: 1, mapping["u1"]: 2}, "frame orientation")
    same(len(edges), 42, "simple adjacency size")
    bridges = [e for e in rows if e["left_side"] == e["right_side"]]
    require(len(bridges) == int(bridge) and all(e["left_side"] == mapping["p_a1"]
            and e["source_stroke_indices"] == [71] for e in bridges), "incorrect dangling edge")
    return {"mapping": mapping, "adapted": adapted, "geometry_audit": audit, "bridges": bridges}


def geometry(frozen):
    """Audit every prefix once, retaining both final maps for independent starts."""
    doc = frozen["drawing"]
    corners = [(0, 0), (900, 0), (900, 600), (0, 600)]
    segments = list(zip(corners, corners[1:] + corners[:1]))
    segments += [(tuple(s["a"]), tuple(s["b"])) for s in doc["strokes"]]
    geom.check_segments(segments)
    cases = [dict(doc, strokes=doc["strokes"][:n]) for n in range(73)]
    request = {"cases": [{"key": geom.digest(d), "document": d} for d in cases]}
    node = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT, check=True,
                          input=json.dumps(request), text=True, capture_output=True,
                          encoding="utf-8", timeout=frozen["node_seconds"])
    batch = json.loads(node.stdout)
    require(len(batch["results"]) == 73 and not batch["coloring_performed"], "batch coverage")
    report = {"plan": reference(path("plan")), "prefixes": [], "inputs": {}}
    for n, (case, result) in enumerate(zip(cases, batch["results"])):
        require(result["status"] == "geometry_ok" and result["key"] == geom.digest(case),
                "geometry prefix " + str(n))
        g = result["geometry"]
        expected = geom.counts(segments[:4+n])
        same(g["original"], expected, "source counts at " + str(n))
        f = expected["edges"] - expected["vertices"] + expected["components"] + 1
        require(f == len(g["faces"]), "Euler discrepancy")
        audit_geometry(g, adapt_exported_geometry(g, drawing=case))
        report["prefixes"].append({**expected, "strokes": n, "faces": f, "sha256": geom.digest(g)})
        if n in (71, 72):
            report["inputs"][CASES[n-71]] = final_case(case, g, n == 72)
    return report


def index():
    """Require the frozen plan and both complete producer records before audit."""
    same(read_report(path("plan")), plan(), "source drift")
    inputs = read_report(path("inputs"))
    same(inputs["plan"], reference(path("plan")), "plan drift")
    result = {"inputs": reference(path("inputs")), "records": {}}
    for key in CASES:
        shard = read_report(path(key))
        require(shard["key"] == key and shard["inputs"] == result["inputs"]
                and shard["seconds"] <= 1800 and shard["result"]["mode"] == "off"
                and shard["result"]["step_limit"] == 89, "incomplete producer")
        result["records"][key] = reference(path(key))
    return result


def main():
    """One CLI stage per immutable checkpoint. No colors pass between starts."""
    start = monotonic()
    stage, = sys.argv[1:]
    frozen = plan()
    if stage == "prepare":
        write_new(path("plan"), frozen)
        same(frozen, read_report(path("plan")), "prepare")
        record = geometry(frozen)
        stage = "inputs"
    elif stage in CASES:
        from scripts.quaternary_nogood_ablation import solve_ablation
        same(frozen, read_report(path("plan")), "frozen input")
        inputs = read_report(path("inputs"))
        same(inputs["plan"], reference(path("plan")), "plan digest")
        adapted = inputs["inputs"][stage]["adapted"]
        result = solve_ablation(adapted["contact_document"], geometry=adapted["geometry"],
                                adapted=adapted, mode=frozen["mode"], step_limit=frozen["step_limit"])
        record = {"inputs": reference(path("inputs")), "result": result, "key": stage,
                  "seconds": monotonic()-start}
    elif stage == "index":
        record = index()
    else:
        raise ValueError("choose prepare, A, B or index")
    write_new(path(stage), record)
    same(record, read_report(path(stage)), "artifact readback")
    if monotonic()-start > frozen["soft_seconds"]:
        raise TimeoutError("stage incomplete")
    print(reference(path(stage)))


if __name__ == "__main__":
    main()
