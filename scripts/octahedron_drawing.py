"""Freeze and check a cube drawing whose simple region dual has an octahedral core.

All checks are geometric. The frame, two rectangles with four joining segments,
and five triangles suffice. No color information is accepted or produced.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from fourcolor.level_sides import level_metadata
from fourcolor.whole_lines import build_whole_lines
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.private_leaf_drawing import check_segments, counts, digest
from scripts.quaternary_geometry_adapter import adapt_exported_geometry


PROTOCOL = "docs/OCTAHEDRON_DRAWING_PROTOCOL-2026-12-23.md"
CENTERS = (("a", 450, 130), ("b", 660, 268), ("c", 470, 472),
           ("d", 235, 340), ("h", 460, 310))
PARTS = (("r", "h"), ("a", "c"), ("b", "d"))


def cycle(points):
    """Return the directed sides of one polygon, including its closing stroke."""
    return list(zip(points, points[1:] + points[:1]))


def drawing():
    """Give the unique ordered input without any color or face annotations."""
    outer = [(160, 70), (740, 70), (740, 530), (160, 530)]
    inner = [(320, 190), (580, 190), (580, 410), (320, 410)]
    edges = cycle(outer) + cycle(inner) + list(zip(outer, inner))
    for _, x, y in CENTERS:
        edges.extend(cycle([(x-12, y-9), (x+12, y-9), (x, y+12)]))
    return {"schemaVersion": 1, "frame": {"width": 900, "height": 600},
            "strokes": [{"a": list(a), "b": list(b)} for a, b in edges]}


def require(ok, message):
    """Keep evidence checks active even under python -O."""
    if not ok:
        raise ValueError(message)


def prefixes():
    """Include every construction stage, with the frame but no strokes at zero."""
    doc = drawing()
    return [dict(doc, strokes=doc["strokes"][:n]) for n in range(28)]


def plan():
    """Bind literal ordered inputs, resource limits, and source bytes."""
    files = {PROTOCOL, "scripts/restart-geometry.mjs", "web/engine.js"}
    for module in tuple(sys.modules.values()):
        source = getattr(module, "__file__", None)
        if source and source.endswith(".py") and Path(source).resolve().is_relative_to(ROOT):
            files.add(Path(source).resolve().relative_to(ROOT).as_posix())
    return {"version": "octahedron-drawing-v1", "seed": None, "drawing": drawing(),
            "prefix_sha256": [digest(item) for item in prefixes()],
            "node_timeout": 60, "soft_seconds": 180,
            "sources": {name: sha256((ROOT / name).read_bytes()).hexdigest()
                        for name in sorted(files)}}


def shore_pair(rows, source):
    """Return the two global identities along a source stroke or the whole frame."""
    pairs = {frozenset((e["left_side"], e["right_side"])) for e in rows
             if (e["frame"] if source is None else source in e["source_stroke_indices"])}
    require(len(pairs) == 1, "inconsistent or missing source " + str(source))
    return pairs.pop()


def identify(adapted):
    """Derive the 12 names from frame and triangle incidences alone."""
    sides = set(adapted["side_order"])
    rows = adapted["atomic_edge_provenance"]
    pairs = {frozenset((e["left_side"], e["right_side"])) for e in rows}
    require(all(len(pair) == 2 for pair in pairs), "unexpected final same-shore edge")
    leaves = {v for v in sides if sum(v in pair for pair in pairs) == 1}
    mapping = {}
    for i, name in enumerate(["r"] + [item[0] for item in CENTERS]):
        sources = [None] if i == 0 else range(12+3*(i-1), 12+3*i)
        contacts = {shore_pair(rows, source) for source in sources}
        require(len(contacts) == 1, "triangle/frame mismatch at " + name)
        pair = contacts.pop()
        require(len(pair & leaves) == 1, "no unique leaf at " + name)
        mapping[name], = pair - leaves
        mapping["p_" + name], = pair & leaves
    require(len(sides) == len(mapping) == 12 and set(mapping.values()) == sides,
            "incomplete face bijection")
    require(mapping["p_r"] == adapted["outer_side_id"], "incorrect exterior")
    # The cube's outer, inner and connecting sides are checked in stroke order.
    for i, (x, y) in enumerate("ra rb rc rd ha hb hc hd da ab bc cd".split()):
        require(shore_pair(rows, i) == {mapping[x], mapping[y]}, "cube side " + str(i))
    target = [(x, y) for left, right in combinations(PARTS, 2) for x in left for y in right]
    target.extend((v, "p_" + v) for group in PARTS for v in group)
    expected = {frozenset((mapping[x], mapping[y])) for x, y in target}
    require(len(expected) == 18 and pairs == expected, "wrong simple dual")

    model = build_whole_lines(adapted["geometry"])
    levels = level_metadata(model)
    for line in model.lines:
        if line["id"] == "frame":
            span = line["spans"][0]
            require([f"S{span['left_side']}", f"S{span['right_side']}"] ==
                    [mapping["p_r"], mapping["r"]], "frame orientation")
            continue
        require(levels[line["id"]]["level"] is None, "ranked inner line")
        top = min(y for x, y in line["endpoints"])
        g = adapted["geometry"]
        for span in line["spans"]:
            for end in ("a", "b"):
                require(g["vertices"][g["edges"][span["edge"]][end]][1] >= top,
                        "mother extremum")
    return {"mapping": mapping, "adjacencies": sorted(sorted(pair) for pair in pairs),
            "unranked_extrema_checked": len(levels)-1, "parts": PARTS}


def verify(report, limits):
    """Compare independent source counts and every hand-predicted face split."""
    segments = cycle([(0, 0), (900, 0), (900, 600), (0, 600)])
    segments += [(tuple(s["a"]), tuple(s["b"])) for s in drawing()["strokes"]]
    require(len(segments) == 31, "source edge count")
    check_segments(segments)
    inputs = prefixes()
    request = {"cases": [{"key": digest(item), "document": item} for item in inputs]}
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
                          input=json.dumps(request), text=True, encoding="utf-8",
                          capture_output=True, timeout=limits["node_timeout"], check=True)
    batch = json.loads(proc.stdout)
    require(batch["coloring_performed"] is False and len(batch["results"]) == 28,
            "geometry-only batch")
    for n, (doc, entry) in enumerate(zip(inputs, batch["results"])):
        require(entry["key"] == limits["prefix_sha256"][n] and entry["status"] == "geometry_ok"
                and entry["coloring_performed"] is False, "geometry export prefix " + str(n))
        g = entry["geometry"]
        original = counts(segments[:4+n])
        require(original == g["original"], "component counts at " + str(n))
        faces = original["edges"] - original["vertices"] + original["components"] + 1
        predicted = 2 + (n >= 4) + (n >= 8) + max(0, min(n, 12)-9) + max(0, n-12)//3
        require(len(g["faces"]) == faces == predicted, "face split at " + str(n))
        adapted = adapt_exported_geometry(g, drawing=doc)
        audit, edges = audit_geometry(g, adapted)
        require(audit["passed"], "geometry audit at " + str(n))
        if n == 9:
            require(len(shore_pair(adapted["atomic_edge_provenance"], 8)) == 1,
                    "first joining edge must be a bridge")
        report["prefixes"].append({"strokes": n, **original, "faces": faces,
                                   "adjacent_pairs": len(edges), "geometry_sha256": digest(g)})
    report.update(identify(adapted))
    report.update(geometry_audit=audit, coloring_performed=False)


def main():
    """Create an immutable manifest first, then verify under its exact bindings."""
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare", type=Path)
    mode.add_argument("--verify", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if bool(args.verify) != bool(args.output):
        parser.error("--verify requires --output and --prepare does not use it")
    start = monotonic()
    frozen = plan()
    if args.prepare:
        with args.prepare.open("x", encoding="utf-8", newline="\n") as out:
            print(json.dumps(frozen, indent=2), file=out)
        return 0
    manifest = args.verify.read_bytes()
    report = {"plan_sha256": sha256(manifest).hexdigest(), "status": "incomplete", "prefixes": []}
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        try:
            require(json.loads(manifest) == frozen, "source or input drift")
            verify(report, frozen)
            report["status"] = "passed"
        except (AssertionError, ValueError) as exc:
            report.update(status="failed", reason=str(exc))
        except Exception as exc:
            report["reason"] = type(exc).__name__
        report["seconds"] = monotonic() - start
        if report["seconds"] > frozen["soft_seconds"]:
            report.update(status="incomplete", reason="soft time limit")
        print(json.dumps(report, indent=2), file=out)
    print(report["status"], report.get("reason", ""), report.get("mapping", {}))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
