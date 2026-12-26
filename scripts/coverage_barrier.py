"""An anchored dodecahedral drawing with a high-width icosahedral dual.

Seal the ordered geometry before measuring width and existence. Neither
independent calculation is invoked by the frozen decision procedure.
"""

from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.cofacial_star import (
    adapt_exported_geometry, audit_geometry, build_whole_lines, check_segments,
    counts, cycle, digest, manifest, path, read_report, reference, require,
    same, shore_pair, write_new,
)

STEM = ROOT / "outputs/coverage-barrier-2026-12-23"
FIGURE = ROOT / "docs/figures/coverage-barrier-2026-12-23.svg"
O = [(450, 37), (700, 219), (605, 513), (295, 513), (200, 219)]
D = [(450, 144), (542, 174), (598, 252), (598, 348), (542, 426),
     (450, 456), (358, 426), (302, 348), (302, 252), (358, 174)]
I = [(499, 233), (529, 326), (450, 383), (371, 326), (401, 233)]
FIVE = range(5)
SEGMENTS = cycle(O)+cycle(D)+cycle(I)+[(O[i], D[2*i]) for i in FIVE]+[(I[i], D[2*i+1]) for i in FIVE]


def plan():
    """Bind the original geometry sources, ordered drawings and audit limits."""
    files = manifest()["sources"]
    for file in [Path(__file__), ROOT / "scripts/cofacial_star.py",
                 ROOT / "docs/COVERAGE_BARRIER_PROTOCOL-2026-12-23.md"]:
        ref = reference(file)
        files[ref["path"]] = ref["sha256"]
    doc = {"schemaVersion": 1, "frame": {"width": 900, "height": 600},
           "strokes": [{"a": list(a), "b": list(b)} for a, b in SEGMENTS]}
    return {"version": "coverage-barrier-v1", "sources": files, "drawing": doc,
            "prefix_hashes": [digest(dict(doc, strokes=doc["strokes"][:i])) for i in range(31)],
            "seed": None, "soft_seconds": 180, "node_seconds": 60, "dfs_nodes": 6000000,
            "anchors": {"p_r": 1, "r": 2}, "subset_limit": 2048}


def identify(data, outer, inner):
    """Label the two rings by the known source incidences and check all 30 dual edges."""
    rows = data["atomic_edge_provenance"]
    names = {"p_r": outer, "r": inner}

    def other(name, stroke):
        """Select the side opposite a previously certified name."""
        pair = shore_pair(rows, stroke)
        require(len(pair) == 2 and names[name] in pair, "unexpected source shores")
        return next(iter(pair - {names[name]}))

    for i in FIVE:
        names[f"U{i}"] = other("r", i)
        names[f"V{i}"] = other(f"U{i}", 6+2*i)
    names["h"] = other("V0", 15)
    require(len(set(names.values())) == len(data["side_order"]) == 13, "face bijection")
    expected = {frozenset((outer, inner))}
    for i in FIVE:
        u, v = f"U{i}", f"V{i}"
        old_u, old_v = f"U{(i-1)%5}", f"V{(i-1)%5}"
        for k, a, b in [(i, "r", u), (5+2*i, u, old_v), (6+2*i, u, v),
                        (15+i, "h", v), (20+i, u, old_u), (25+i, v, old_v)]:
            pair = frozenset((names[a], names[b]))
            require(shore_pair(rows, k) == pair, "dual edge " + str(k))
            expected.add(pair)
    require(len(expected) == 31 and expected == {frozenset((e["left_side"], e["right_side"])) for e in rows},
            "unexpected global edge")
    return {"mapping": names, "simple_edges": sorted(sorted(p) for p in expected)}


def geometry(frozen, deadline):
    """Independently check the component count, face splits, and the two bridges."""
    doc = frozen["drawing"]
    segments = cycle([(0, 0), (900, 0), (900, 600), (0, 600)]) + SEGMENTS
    check_segments(segments)
    inputs = [{"key": k, "document": dict(doc, strokes=doc["strokes"][:i])}
              for i, k in enumerate(frozen["prefix_hashes"])]
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
                          input=json.dumps({"cases": inputs}), capture_output=True,
                          text=True, encoding="utf-8", check=True, timeout=frozen["node_seconds"])
    batch = json.loads(proc.stdout)
    require(len(batch["results"]) == 31 and not batch["coloring_performed"], "geometry batch")
    prefixes = []
    for n, (item, source) in enumerate(zip(batch["results"], inputs)):
        deadline()
        require(item["key"] == source["key"] and item["status"] == "geometry_ok"
                and not item["coloring_performed"], "geometry " + str(n))
        g = item["geometry"]
        original = counts(segments[:4+n])
        same(original, g["original"], "original counts")
        faces = original["edges"]-original["vertices"]+original["components"]+1
        require(faces == len(g["faces"]) == 2+sum(i <= n for i in (5,15,20,22,23,24,25,27,28,29,30)),
                "split at " + str(n))
        model = build_whole_lines(g)
        dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
        outer, inner = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(outer == "S"+str(g["outerFace"]) and outer != inner, "frame orientation")
        data = adapt_exported_geometry(g, anchors={outer: 1, inner: 2}, drawing=source["document"])
        audit, edges = audit_geometry(g, data)
        require(audit["passed"] and audit["faces"] == faces, "geometry audit")
        if n in (21, 26):
            require(len(shore_pair(data["atomic_edge_provenance"], n-1)) == 1, "primal bridge")
        raw = data["contact_document"]
        prefixes.append({"strokes": n, "raw": raw, "raw_sha256": digest(raw), "geometry_sha256": digest(g),
                         "faces": faces, "original": original, "audit": audit, "distinct_pairs": len(edges)})
    return {"prefixes": prefixes, "final": identify(data, outer, inner), "coloring_performed": False}


def width(vertices, edges, limit):
    """Use a subset path-reachability DP and recheck the optimum by clique fill."""
    n = len(vertices)
    full = (1 << n)-1
    require(full+1 <= limit, "subset bound")
    graph = {v: set() for v in vertices}
    for a, b in edges:
        if a in graph and b in graph:
            graph[a].add(b)
            graph[b].add(a)
    degrees = {v: len(ns) for v, ns in graph.items()}
    adj = [sum(1 << i for i, u in enumerate(vertices) if u in graph[v]) for v in vertices]
    dp, first = [0]*(full+1), [None]*(full+1)
    for removed in range(full-1, -1, -1):
        choices = []
        for i, nb in enumerate(adj):
            if removed >> i & 1:
                continue
            # Only eliminated vertices can be internal points of the path.
            explored, reach = 0, nb
            while frontier := reach & removed & ~explored:
                step = frontier & -frontier
                explored |= step
                reach |= adj[step.bit_length()-1]
            nxt = removed | (1 << i)
            choices.append((max((reach & ~nxt).bit_count(), dp[nxt]), i))
        dp[removed], first[removed] = min(choices)
    mask, trace = 0, []
    while mask != full:
        i = first[mask]
        v = vertices[i]
        neighbors = graph.pop(v)
        trace.append([v, sorted(neighbors)])
        for w in neighbors:
            graph[w].discard(v)
            graph[w].update(neighbors-{w})
        mask |= 1 << i
    require(max((len(row[1]) for row in trace), default=0) == dp[0], "explicit fill mismatch")
    return {"width": dp[0], "degrees": degrees, "subsets": full+1, "dp_sha256": digest(dp), "order": trace}


def independent(item, frozen):
    """Count assignments on all distinct real separators and save a complete witness."""
    raw = item["raw"]
    require(item["raw_sha256"] == digest(raw), "raw digest")
    sides, pins = raw["sides"], raw["anchors"]
    edges = sorted({tuple(sorted((e["left"], e["right"]))) for e in raw["lines"] if e["kind"] == "separator"})
    require(len(edges) == item["distinct_pairs"] and all(a != b for a, b in edges), "true separators")
    free = [v for v in sides if v not in pins]
    cert = width(free, edges, frozen["subset_limit"])
    assignment, witness, count, nodes = {}, None, 0, 0
    adjacency = {v: {a if b == v else b for a, b in edges if v in (a, b)} for v in sides}

    def visit(i):
        """Prune exactly on a violated true edge to an already assigned vertex."""
        nonlocal witness, count, nodes
        nodes += 1
        if nodes > frozen["dfs_nodes"]:
            raise TimeoutError("node cap")
        if i == len(sides):
            count += 1
            if witness is None:
                witness = assignment.copy()
            return
        v = sides[i]
        for c in ((pins[v],) if v in pins else (1, 2, 3, 4)):
            if all(assignment.get(u) != c for u in adjacency[v]):
                assignment[v] = c
                visit(i+1)
                del assignment[v]

    visit(0)
    require(witness is not None and set(witness) == set(sides) and pins.items() <= witness.items()
            and all(witness[a] != witness[b] for a, b in edges), "bad witness")
    return {"strokes": item["strokes"], **cert, "solutions": count, "nodes": nodes,
            "witness": witness, "raw_sha256": item["raw_sha256"]}


def figure(result):
    """Draw the verified source map and residual degrees, not an elimination order."""
    lines = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1330 746" width="1330" height="746">',
             '<title>十二面体原图与二十面体对偶 · Anchored icosahedral residual</title>',
             '<style>text {font-family:Arial,"Microsoft YaHei",sans-serif;fill:#142f41}</style>',
             '<rect width="1330" height="746" fill="#fafbf9"/>',
             '<text x="32" y="50" font-size="30" font-weight="700">十二面体原图与二十面体对偶</text>',
             '<text x="485" y="49" font-size="21">Dodecahedral map · Icosahedral dual</text>',
             '<g transform="translate(34,104)">',
             '<rect width="900" height="600" stroke="#60778a" stroke-width="3" fill="#eaf0f6"/>']

    def poly(points, color):
        """Color regions by their residual degrees, with a separate band for the anchors."""
        coords = " ".join(f"{x},{y}" for x, y in points)
        lines.append(f'<polygon points="{coords}" fill="{color}" stroke="#142f41" stroke-width="2.5"/>')

    for i in FIVE:
        poly([O[i], O[(i+1)%5], D[(2*i+2)%10], D[2*i+1], D[2*i]], "#fde4c9")
        poly([I[i], I[(i+1)%5], D[(2*i+3)%10], D[(2*i+2)%10], D[2*i+1]], "#c6e8dc")
    poly(I, "#c6e8dc")
    for prefix, pos in [("U", [(558,151),(624,356),(450,481),(276,356),(342,151)]),
                        ("V", [(561,264),(519,395),(381,395),(339,264),(450,183)])]:
        for i, (x, y) in enumerate(pos):
            lines.append(f'<text x="{x}" y="{y+7}" font-size="21" text-anchor="middle">{prefix}{i}</text>')
    lines += ['<text x="450" y="307" font-size="22" text-anchor="middle">h</text>',
              '<text x="12" y="-13" font-size="18">p_r = 1</text>',
              '<text x="28" y="38" font-size="21">r = 2</text>', '</g>']
    labels = [(158,25,"保留未锚定的 11 个面"), (197,17,"11 unpinned dual vertices"),
              (273,22,"U0–U4　各有 4 个剩余邻点"), (313,22,"V0–V4、h　各有 5 个"),
              (393,24,"第一步至少需要宽度 4"),
              (448,22,"最优诱导宽度  "+str(result["width"])),
              (490,17,"Optimal induced width"),
              (567,22,"双锚下仍有 "+str(result["solutions"])+" 份配色"),
              (611,17,"Proper labeled colorings exist"),
              (685,17,"填色表示度数组别，不是配色方案。")]
    for y, size, label in labels:
        lines.append(f'<text x="972" y="{y}" font-size="{size}">{label}</text>')
    for y, c in [(257,"#fde4c9"),(297,"#c6e8dc")]:
        lines.append(f'<rect x="946" y="{y}" width="17" height="17" fill="{c}"/>')
    svg = "\n".join(lines+["</svg>"])+"\n"
    ElementTree.fromstring(svg)
    return svg.encode()


def main():
    """Run exactly one stage and require matching evidence from all earlier stages."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "geometry", "check"))
    parser.add_argument("--stem", type=Path, default=STEM)
    parser.add_argument("--figure", type=Path, default=FIGURE)
    args = parser.parse_args()
    stem = args.stem.resolve()
    t0 = monotonic()
    frozen = plan()
    file = path(stem, "plan.json")
    if args.stage == "prepare":
        write_new(file, frozen)
        print(reference(file))
        return 0
    same(read_report(file), frozen, "source or input drift")
    geom = path(stem, "geometry.json.gz")
    target = geom if args.stage == "geometry" else path(stem, "check.json")
    require(not target.exists(), "fresh stem required")
    report = {"status": "incomplete", "plan": reference(file), "seed": None, "stage": args.stage}

    def deadline():
        """Exhaustion must not be recorded as success."""
        if monotonic()-t0 > frozen["soft_seconds"]:
            raise TimeoutError("stage deadline")

    try:
        if args.stage == "geometry":
            report.update(geometry(frozen, deadline))
        else:
            saved = read_report(geom)
            require(saved["plan"] == report["plan"] and saved["status"] == "passed", "geometry incomplete")
            same(geometry(frozen, deadline), {k: saved[k] for k in ("prefixes", "final", "coloring_performed")},
                 "replayed geometry differs")
            report.update(geometry=reference(geom), mapping=saved["final"]["mapping"], prefixes=[])
            for p in saved["prefixes"]:
                deadline()
                report["prefixes"].append(independent(p, frozen))
            final = report["prefixes"][-1]
            degrees = {v: final["degrees"][s] for v, s in report["mapping"].items() if v not in ("r", "p_r")}
            require(all(d == (4 if v.startswith("U") else 5) for v, d in degrees.items()), "residual degree")
            report.update(final_degrees=degrees, width=final["width"], solutions=final["solutions"],
                          witness=final["witness"], first_above_three=next(p["strokes"] for p in
                          report["prefixes"] if p["width"] > 3))
            content = figure(final)
            if not args.figure.exists():
                with args.figure.open("xb") as f:
                    f.write(content)
            require(args.figure.read_bytes() == content, "figure readback")
            report["figure"] = reference(args.figure)
        deadline()
        report["status"] = "passed"
    except (TimeoutError, MemoryError, subprocess.TimeoutExpired) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (ValueError, AssertionError) as exc:
        print("disagreement:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    report["seconds"] = monotonic()-t0
    write_new(target, report)
    same(read_report(target), report, "readback")
    print(report["status"], report.get("width"), report.get("solutions"), reference(target))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
