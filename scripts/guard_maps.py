"""Seal two additional drawing histories with an independent dual contraction audit.

This module never chooses a face color or evaluates a support oracle. The
only fixed colors are the two project frame anchors. All strokes, expected
contact pairs and split positions are fixed before the first export.
"""

from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.cofacial_star import (
    adapt_exported_geometry, audit_geometry, build_whole_lines, check_segments,
    counts, cycle, digest, manifest as parent_manifest, path, read_report,
    reference, require, same, shore_pair, write_new,
)

DEFAULT = ROOT / "outputs/guard-maps-2026-12-23"
PROTOCOL = ROOT / "docs/GUARD_MAPS_PROTOCOL-2026-12-23.md"
FRAME = [(0, 0), (900, 0), (900, 600), (0, 600)]
CENTER = (450, 300)


def layouts():
    """List clockwise source corners and the starting spoke parity per belt."""
    hexagon = [
        [(450, 36), (679, 168), (679, 432), (450, 564), (221, 432), (221, 168)],
        [(450, 144), (528, 165), (585, 222), (606, 300), (585, 378), (528, 435),
         (450, 456), (372, 435), (315, 378), (294, 300), (315, 222), (372, 165)],
        [(490, 232), (529, 300), (490, 368), (410, 368), (371, 300), (410, 232)],
    ]
    square = [
        [(450, 20), (730, 300), (450, 580), (170, 300)],
        [(450, 133), (567, 183), (617, 300), (567, 417),
         (450, 467), (333, 417), (283, 300), (333, 183)],
        [(450, 191), (527, 223), (559, 300), (527, 377),
         (450, 409), (373, 377), (341, 300), (373, 223)],
        [(450, 248), (502, 300), (450, 352), (398, 300)],
    ]
    return {"hex-belt": (hexagon, [6, 18, 24, *range(26, 31), *range(32, 37)]),
            "square-stack": (square, [4, 12, 20, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36])}


def specification(rings, splits):
    """Build source lines and a separate hand-labelled final dual lookup."""
    n = len(rings[0])
    names = "UV" if n == 6 else "UVW"
    strokes = [edge for ring in rings for edge in cycle(ring)]
    for k, (outer, inner) in enumerate(zip(rings, rings[1:])):
        for i in range(n):
            j = 2*i+k%2
            strokes.append((outer[i if k == 0 else j], inner[i if k+2 == len(rings) else j]))

    # Each even intermediate edge touches the previous V sector, and each
    # odd edge the current V sector. The innermost ring meets the last belt.
    dual = [["r", f"U{i}"] for i in range(n)]
    for letter in names[::2]:
        for i in range(n):
            dual.extend([[f"{letter}{i}", f"V{(i-1)%n}"], [f"{letter}{i}", f"V{i}"]])
    dual.extend([[f"{names[-1]}{i}", "h"] for i in range(n)])
    for letter in names:
        dual.extend([[f"{letter}{(i-1)%n}", f"{letter}{i}"] for i in range(n)])
    require(len(dual) == len(strokes) == len({frozenset(x) for x in dual}) == 36, "edge totals")
    degrees = Counter(name for e in dual for name in e)
    require(Counter(degrees.values()) == ({5: 12, 6: 2} if n == 6 else {4: 2, 5: 8, 6: 4}),
            "terminal degree distribution")
    doc = {"schemaVersion": 1, "frame": {"width": 900, "height": 600},
           "strokes": [{"a": list(a), "b": list(b)} for a, b in strokes]}
    return {"drawing": doc, "splits": splits, "dual": dual, "degrees": dict(degrees)}


def manifest():
    """Bind both complete source documents and all prefixes, preserving order."""
    sources = parent_manifest()["sources"]
    for item in (PROTOCOL, Path(__file__), ROOT/"scripts/cofacial_star.py"):
        ref = reference(item)
        sources[ref["path"]] = ref["sha256"]
    families, cases = {}, []
    for label, (rings, splits) in layouts().items():
        families[label] = specification(rings, splits)
        doc = families[label]["drawing"]
        for n in range(37):
            d = dict(doc, strokes=doc["strokes"][:n])
            cases.append({"id": len(cases), "family": label, "strokes": n, "mode": "off",
                          "control": "prefix", "extra": {}, "input_sha256": digest(d)})
    return {"version": "guard-maps-v1", "seed": None, "sources": sources, "node_seconds": 60,
            "soft_seconds": 180, "families": families, "cases": cases}


def verify_layout(rings, doc):
    """Check convexity, strict nesting, unclipped spokes and exact noncrossing."""
    def orient(a, b, c):
        """Positive signed area is clockwise in the screen coordinate system."""
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

    for outer, inner in zip([FRAME]+rings, rings+[[CENTER]]):
        for a, b in cycle(outer):
            require(all(orient(a, b, p) > 0 for p in outer+inner+[CENTER] if p not in (a, b)),
                    "convexity or nesting")
    seg = [(tuple(l["a"]), tuple(l["b"])) for l in doc["strokes"]]
    require(seg[:24] == [edge for ring in rings for edge in cycle(ring)], "polygon order")
    target = Counter(v for edge in seg for v in edge)
    require(len(target) == 24 and set(target.values()) == {3}, "not cubic")
    check_segments(cycle(FRAME)+seg)
    for a, b in seg[24:]:
        band = next(i for i, ring in enumerate(rings) if a in ring)
        inner = rings[band+1]
        j = inner.index(b)
        require(orient(inner[j-1], b, a) < 0 and orient(b, inner[(j+1)%len(inner)], a) < 0,
                "spoke enters inner polygon")


def certify_shores(data, dual, n):
    """Delete absent primal edges by identifying their two final dual vertices.

    A prefix face is determined by the set of retained lines on its boundary
    together with a frame-exterior flag. Compare both shores even on bridges.
    """
    names = {"p_r"} | {v for pair in dual for v in pair}
    classes = {x: x for x in names}
    for a, b in dual[n:]:
        old, new = classes[b], classes[a]
        classes = {x: new if v == old else v for x, v in classes.items()}
    records = data["atomic_edge_provenance"]
    expected = [{classes[u], classes[v]} for u, v in [("p_r", "r")]+dual[:n]]
    actual = [set(shore_pair(records, k)) for k in [None, *range(n)]]

    def by_signature(vertices, shore_sets, outside):
        """Only the unseparated two-face frame needs an extra distinguishing flag."""
        keyed = {(v == outside, tuple(i for i, pair in enumerate(shore_sets) if v in pair)): v
                 for v in vertices}
        require(len(keyed) == len(vertices), "ambiguous incidence signature")
        return keyed

    left = by_signature(set(classes.values()), expected, classes["p_r"])
    right = by_signature(data["side_order"], actual, data["outer_side_id"])
    require(left.keys() == right.keys(), "unexpected shore incidence")
    mapping = {left[k]: right[k] for k in left}
    require([{mapping[x] for x in e} for e in expected] == actual, "stroke-to-face audit")
    require(len(records) >= n+4 and all(s["frame"] or len(s["source_stroke_indices"]) == 1
                                        for s in records), "overlap or absent span")
    simple = sorted({tuple(sorted(pair)) for pair in actual if len(pair) == 2})
    return {"mapping": {x: mapping[classes[x]] for x in sorted(names)},
            "simple_edges": [list(pair) for pair in simple],
            "bridge_strokes": [j for j, p in enumerate(expected[1:]) if len(p) == 1]}


def produce(plan, start):
    """Export in a single geometry-only batch and independently audit each row."""
    for family, info in plan["families"].items():
        verify_layout(layouts()[family][0], info["drawing"])
    batch = []
    for c in plan["cases"]:
        doc = plan["families"][c["family"]]["drawing"]
        d = dict(doc, strokes=doc["strokes"][:c["strokes"]])
        require(digest(d) == c["input_sha256"], "changed prefix")
        batch.append({"key": str(c["id"]), "document": d})
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
                          input=json.dumps({"cases": batch}), capture_output=True,
                          text=True, encoding="utf-8", check=True, timeout=plan["node_seconds"])
    result = json.loads(proc.stdout)
    require(len(result["results"]) == 74 and not result["coloring_performed"], "export total")
    cases, identities = [], {}
    for c, src, item in zip(plan["cases"], batch, result["results"], strict=True):
        require(monotonic()-start < plan["soft_seconds"], "geometry incomplete")
        require(item["key"] == src["key"] and item["status"] == "geometry_ok" and
                not item["coloring_performed"], "bad export "+str(c["id"]))
        g, doc, n = item["geometry"], src["document"], c["strokes"]
        spec = plan["families"][c["family"]]
        original = counts(cycle(FRAME)+[(tuple(l["a"]), tuple(l["b"])) for l in doc["strokes"]])
        same(original, g["original"], "component count")
        faces = original["edges"]-original["vertices"]+original["components"]+1
        require(faces == len(g["faces"]) == 2+sum(t <= n for t in spec["splits"]), "face splits")
        model = build_whole_lines(g)
        dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
        p, r = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(p == "S"+str(g["outerFace"]) and (p, r) == ("S0", "S1"), "frame orientation")
        data = adapt_exported_geometry(g, anchors={p: 1, r: 2}, drawing=doc)
        audit, edges = audit_geometry(g, data)
        require(audit["passed"] and audit["faces"] == faces, "geometry audit")
        receipt = certify_shores(data, spec["dual"], n)
        require(receipt["mapping"]["p_r"] == p and receipt["mapping"]["r"] == r,
                "contraction frame labels")
        sides = data["side_order"]
        require(sorted(sorted((sides[x], sides[y])) for x, y in edges) == receipt["simple_edges"],
                "simple adjacency")
        if n == 36:
            require(len(receipt["simple_edges"]) == 37 and len(sides) == 15, "final size")
            identities[c["family"]] = receipt
        cases.append({**c, "adapted": data, "audit": audit, "edges": [list(e) for e in edges],
                      "contraction": receipt})
    return {"identities": identities, "cases": cases, "coloring_performed": False}


def main():
    """Keep the preparation and geometry stages independent and write-once."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("prepare", "geometry"))
    ap.add_argument("--stem", type=Path, default=DEFAULT)
    args = ap.parse_args()
    start = monotonic()
    plan = manifest()
    file = path(args.stem, "plan.json.gz")
    if args.stage == "prepare":
        require(monotonic()-start < plan["soft_seconds"], "plan incomplete")
        write_new(file, plan)
        print(reference(file))
        return
    same(read_report(file), plan, "changed plan")
    data = produce(plan, start)
    archive = path(args.stem, "inputs.json.gz")
    write_new(archive, data)
    same(data, read_report(archive), "input readback")
    require(monotonic()-start < plan["soft_seconds"], "production incomplete")
    index = {"files": [reference(f) for f in (file, archive)], "cases": len(data["cases"]),
             "status": "passed", "seconds": monotonic()-start, "coloring_performed": False}
    write_new(path(args.stem, "index.json"), index)
    print(index)


if __name__ == "__main__":
    main()
