"""A fixed 71-stroke plane map with a private-leaf Havel region graph.

The construction is independent of the labeling algorithm. The command-line
check freezes inputs first and audits geometry only, including dangling strokes.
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
PROTOCOL = "docs/PRIVATE_LEAF_DRAWING_PROTOCOL-2026-12-23.md"
CENTERS = (
    ("v1", 450, 260), ("u2", 330, 320), ("v2", 570, 320),
    ("a1", 300, 120), ("b1", 300, 177), ("y1", 400, 146),
    ("c1", 600, 120), ("d1", 600, 177), ("z1", 500, 146),
    ("a2", 430, 358), ("b2", 470, 358), ("y2", 450, 397),
    ("c2", 430, 482), ("d2", 470, 482), ("z2", 450, 437),
)


def drawing():
    """Return a fresh uncolored drawing in screen coordinates, exterior p_u1.

    Start with the tetrahedral subdivision P-Q-T around O. Replace, rather
    than draw, the opposite borders PQ (u1/v1) and OT (u2/v2). The remaining
    PT, QT, PO, QO separate the two groups of terminals. Each replacement
    makes six triangular regions LFU, LFV, FUV, RGU, RGV, GUV for a,b,y,c,d,z.
    U faces the u side and V the v side. Each closed inner triangle isolates
    one private leaf. The rectangle itself separates u1 from its own leaf.
    """
    p, q, o, t = (150, 150), (750, 150), (450, 300), (450, 550)
    edges = [(p, t), (q, t), (p, o), (q, o)]
    for left, right, u, v, f, g in (
        (p, q, (450, 60), (450, 230), (300, 150), (600, 150)),
        (o, t, (390, 415), (510, 415), (450, 360), (450, 480)),
    ):
        edges.extend(((left, u), (left, f), (left, v),
                      (right, u), (right, g), (right, v),
                      (f, u), (f, v), (g, u), (g, v), (u, v)))
    for _, x, y in CENTERS:
        a, b, c = (x - 5, y - 4), (x + 5, y - 4), (x, y + 5)
        edges.extend(((a, b), (b, c), (c, a)))
    return {"schemaVersion": 1, "frame": {"width": 900, "height": 600},
            "strokes": [{"a": list(a), "b": list(b)} for a, b in edges]}


def require(condition, message):
    """Keep evidence checks active even with optimized Python."""
    if not condition:
        raise ValueError(message)


def digest(value):
    """Hash canonical JSON including stroke order and direction."""
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(data.encode("utf-8")).hexdigest()


def prefixes():
    """Keep the empty frame and every stroke prefix without deduplication."""
    raw = drawing()
    return [dict(raw, strokes=raw["strokes"][:n]) for n in range(72)]


def plan():
    """Bind the geometry modules loaded by the standalone checker and all inputs."""
    files = {PROTOCOL, "scripts/restart-geometry.mjs", "web/engine.js"}
    for module in tuple(sys.modules.values()):
        name = getattr(module, "__file__", None)
        if name and name.endswith(".py") and Path(name).resolve().is_relative_to(ROOT):
            files.add(Path(name).resolve().relative_to(ROOT).as_posix())
    return {"version": 1, "drawing": drawing(), "seeds": [],
            "prefix_sha256": [digest(item) for item in prefixes()],
            "sources": {key: sha256((ROOT / key).read_bytes()).hexdigest()
                        for key in sorted(files)}}


def check_segments(segments):
    """Exact integer tests on source strokes. Only common endpoints may meet."""
    def cross(a, b, c):
        return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

    for (a, b), (c, d) in combinations(segments, 2):
        require({a, b} != {c, d}, "duplicate segment")
        for x, y, z in ((a, b, c), (a, b, d), (c, d, a), (c, d, b)):
            if z not in (x, y) and not cross(x, y, z):
                require(not min(x, y) < z < max(x, y), "unintended contact")
        require(not (cross(a, b, c) * cross(a, b, d) < 0
                     and cross(c, d, a) * cross(c, d, b) < 0), "crossing")


def counts(segments):
    """Count connected components of the unsplit real input, without Node."""
    graph = {}
    for a, b in segments:
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)
    unseen, components = set(graph), 0
    while unseen:
        components += 1
        queue = [unseen.pop()]
        while queue:
            new = graph[queue.pop()] & unseen
            unseen -= new
            queue.extend(new)
    return {"vertices": len(graph), "edges": len(segments), "components": components}


def identify(adapted):
    """Use only real frame/triangle incidences to label faces, then test every pair."""
    sides = set(adapted["side_order"])
    contacts = adapted["atomic_edge_provenance"]
    pairs = {frozenset((e["left_side"], e["right_side"])) for e in contacts}
    require(all(len(pair) == 2 for pair in pairs), "unexpected final primal bridge")
    leaves = {side for side in sides if sum(side in edge for edge in pairs) == 1}
    mapping = {}
    for i, name in enumerate(["u1"] + [row[0] for row in CENTERS]):
        # The first source of the ith inner triangle is 26 + 3*(i-1).
        ids = range(26 + 3*(i-1), 26 + 3*i)
        shore_pairs = {frozenset((e["left_side"], e["right_side"])) for e in contacts
                       if (e["frame"] if not i else set(e["source_stroke_indices"]) & set(ids))}
        require(len(shore_pairs) == 1, f"inconsistent triangle/frame shores at {name}")
        pair = shore_pairs.pop()
        require(len(pair & leaves) == 1, f"no unique leaf at {name}")
        mapping[name], = pair - leaves
        mapping["p_" + name], = pair & leaves
    require(len(sides) == len(mapping) == 32 and set(mapping.values()) == sides,
            "incomplete bijection")
    require(mapping["p_u1"] == adapted["outer_side_id"], "incorrect exterior")
    target = [(a+i, b+i) for i in "12" for a, b in
              "ab ay by cd cz dz yz ua uc vb vd".split()]
    target += [(x+"1", y+"2") for x in "uv" for y in "uv"]
    target += [(name, "p_" + name) for name in mapping if not name.startswith("p_")]
    expected = {frozenset((mapping[a], mapping[b])) for a, b in target}
    require(len(expected) == 42 and expected == pairs, "simple region graph differs")
    return {"mapping": mapping, "adjacencies": sorted(sorted(pair) for pair in pairs)}


def verify(report, adapt, audit):
    """Batch the geometry-only exporter and check each prefix in order."""
    corners = [(0, 0), (900, 0), (900, 600), (0, 600)]
    segments = list(zip(corners, corners[1:] + corners[:1]))
    segments += [(tuple(s["a"]), tuple(s["b"])) for s in drawing()["strokes"]]
    require(len(segments) == 75, "stroke count")
    check_segments(segments)
    inputs = prefixes()
    request = {"cases": [{"key": digest(item), "document": item} for item in inputs]}
    result = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
                            input=json.dumps(request), text=True, encoding="utf-8",
                            capture_output=True, timeout=60, check=True)
    data = json.loads(result.stdout)
    require(data["coloring_performed"] is False and len(data["results"]) == 72,
            "unexpected geometry batch")
    for n, (raw, row) in enumerate(zip(inputs, data["results"])):
        require(row["key"] == digest(raw) and row["status"] == "geometry_ok"
                and row["coloring_performed"] is False, f"export prefix {n}: {row['errors']}")
        geometry = row["geometry"]
        original = counts(segments[:4+n])
        require(geometry["original"] == original, f"source counts at prefix {n}")
        faces = original["edges"] - original["vertices"] + original["components"] + 1
        require(len(geometry["faces"]) == faces, f"Euler check at prefix {n}")
        if n >= 26:
            require(faces == 17 + (n-26)//3, f"leaf split at prefix {n}")
        adapted = adapt(geometry, drawing=raw)
        audit(geometry, adapted)
        report["prefixes"].append({"strokes": n, **original, "faces": faces,
                                   "geometry_sha256": digest(geometry)})
    report.update(identify(adapted))
    report.update(mothers=len(adapted["whole_lines"]), coloring_performed=False)


def main():
    """Create new files exclusively. Missing evidence and resource limits never pass."""
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--prepare", type=Path)
    modes.add_argument("--verify", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if bool(args.verify) != bool(args.output):
        parser.error("--output belongs to --verify only")
    sys.path.insert(0, str(ROOT))
    from scripts.quaternary_geometry_adapter import adapt_exported_geometry
    from scripts.audit_quaternary_geometry import audit_geometry
    start = monotonic()
    frozen = plan()
    if args.prepare:
        with args.prepare.open("x", encoding="utf-8") as stream:
            print(json.dumps(frozen, indent=2), file=stream)
        return 0
    report = {"status": "incomplete", "prefixes": [], "plan_sha256": digest(frozen)}
    with args.output.open("x", encoding="utf-8") as stream:
        try:
            require(json.loads(args.verify.read_bytes()) == frozen, "input/source drift")
            verify(report, adapt_exported_geometry, audit_geometry)
            report["status"] = "passed"
        except (ValueError, AssertionError) as exc:
            report.update(status="failed", reason=str(exc))
        except Exception as exc:
            report["reason"] = type(exc).__name__
        report["seconds"] = monotonic() - start
        if report["seconds"] > 180:
            report.update(status="incomplete", reason="time limit")
        print(json.dumps(report, indent=2), file=stream)
    print(report["status"], report.get("reason", ""), report.get("mapping", {}))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
