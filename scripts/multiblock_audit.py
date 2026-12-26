"""Freeze a two-octahedron drawing and compare two cache policies with raw DFS."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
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

DEFAULT = ROOT / "outputs/multiblock-2026-12-23"
K = (1, 2, 3, 4)


def drawing():
    """The two cube corners are joined by a triangular seam through the frame."""
    p, q, y = (300, 0), (0, 300), (250, 250)
    u, v, w = (210, 60), (60, 60), (60, 210)
    small = [(110, 110), (190, 110), (190, 190), (110, 190)]
    big = [(350, 250), (700, 250), (700, 470), (350, 470)]
    lines = [(p, y), (y, q), (p, u), (u, v), (v, w), (w, q)]
    lines.extend(cycle(small))
    lines.extend(zip(small, [v, u, y, w]))
    lines.extend(cycle(big))
    lines.extend(zip(big, [y, (900, 0), (900, 600), (0, 600)]))
    for a, b, c in [((420, 250), (470, 300), (520, 250)), ((190, 130), (170, 150), (190, 170))]:
        lines.extend([(a, b), (b, c)])
    return dict(schemaVersion=1, frame=dict(width=900, height=600),
                strokes=[dict(a=list(a), b=list(b)) for a, b in lines])


def queries():
    """Preserve duplicate rollback queries. Every item is a complete premise."""
    names = "abcdhxABCDHX"
    rows = [{}]
    for scope in list(names)+list(combinations(names, 2))+["cdAB", "CDab", "cCxX", "abhABH"]:
        rows.extend(dict(zip(scope, word)) for word in product(K, repeat=len(scope)))
    stack = list(zip("cdABxX", [3, 4, 3, 4, 1, 3]))
    rows.extend(dict(stack[:n]) for n in [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1, 0])
    return rows


def plan():
    """Bind immutable geometry tools, controls and all query words before production."""
    sources = parent_manifest()["sources"].copy()
    for f in [ROOT/"docs/MULTIBLOCK_PROTOCOL-2026-12-23.md", Path(__file__)]+[
            ROOT/"scripts"/(n+".py") for n in ("multiblock_messages", "automatic_blocks",
            "three_port_transfer", "rim_projection", "ternary_bag_join", "cofacial_star")]:
        ref = reference(f)
        sources[ref["path"]] = ref["sha256"]
    doc = drawing()
    docs = [dict(doc, strokes=doc["strokes"][:i]) for i in range(27)]
    return dict(drawing=doc, prefixes=list(map(digest, docs)), sources=sources, seed=None,
                capacities=[128, 1], seconds=180, node_seconds=60, visits=1000000, queries=queries())


def geometric_count(doc):
    """Split actual stroke/frame endpoints before exact integer checks."""
    lines = cycle([(0, 0), (900, 0), (900, 600), (0, 600)])
    lines.extend((tuple(s["a"]), tuple(s["b"])) for s in doc["strokes"])
    points = set().union(*[set(e) for e in lines])
    atoms = []
    for a, b in lines:
        x, y = sorted((a, b))
        row = sorted(t for t in points if x <= t <= y and
                     (t[0]-x[0])*(y[1]-x[1]) == (y[0]-x[0])*(t[1]-x[1]))
        atoms.extend(zip(row, row[1:]))
    check_segments(atoms)
    return counts(atoms)


def identify(adapted, r, other):
    """Derive face IDs by original segment incidence and compare the full dual."""
    names = {"r": r, "R": other}
    rows = adapted["atomic_edge_provenance"]
    for i, left, right in [(2,"R","A"),(5,"R","B"),(3,"R","D"),(4,"R","C"),
                           (6,"D","H"),(0,"A","a"),(1,"B","b"),(17,"b","h"),(16,"h","c"),
                           (15,"h","d"),(22,"h","x"),(24,"H","X")]:
        pair = shore_pair(rows, i)
        require(names[left] in pair and len(pair) == 2, "bad incidence "+str(i))
        names[right], = pair-{names[left]}
    require(len(set(names.values())) == 14 and set(names.values()) == set(adapted["side_order"]), "IDs")
    edges = ["rR", "aA", "bB", "ax", "hx", "AX", "HX"]
    for roles in [("rh", "ac", "bd"), ("RH", "AC", "BD")]:
        edges += [a+b for x, y in combinations(roles, 2) for a in x for b in y]
    got = {frozenset((e["left_side"], e["right_side"])) for e in rows}
    require(got == {frozenset((names[a], names[b])) for a, b in edges}, "simple dual")
    return names


def geometry(p):
    """Check all ordered prefixes and retain the final unpropagated contact input."""
    d = p["drawing"]
    batch = [{"key": key, "document": dict(d, strokes=d["strokes"][:i])}
             for i, key in enumerate(p["prefixes"])]
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT, capture_output=True,
                          text=True, encoding="utf-8", input=json.dumps({"cases": batch}),
                          timeout=p["node_seconds"], check=True)
    response = json.loads(proc.stdout)
    require(not response["coloring_performed"], "geometry painted")
    prefixes = []
    for req, item in zip(batch, response["results"], strict=True):
        doc = req["document"]
        require(item["key"] == digest(doc) == req["key"] and item["status"] == "geometry_ok", "export")
        g = item["geometry"]
        hand = geometric_count(doc)
        same(g["original"], hand, "atomized counts")
        model = build_whole_lines(g)
        dart = next(line for line in model.lines if line["id"] == "frame")["spans"][0]["dart"]
        r, other = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(r == "S"+str(g["outerFace"]) and r != other, "frame")
        data = adapt_exported_geometry(g, anchors={r: 1, other: 2}, drawing=doc)
        audit, edges = audit_geometry(g, data)
        require(audit["passed"] and audit["faces"] == hand["edges"]-hand["vertices"]+hand["components"]+1,
                "Euler faces")
        prefixes.append(dict(strokes=len(doc["strokes"]), audit=audit, counts=hand, edges=len(edges),
                             geometry_sha256=digest(g)))
    return dict(mapping=identify(data, r, other), prefixes=prefixes, adapted=data)


def normalize(r):
    """Strip only the old constructor's diagnostic pin lists and cache miss report."""
    return {**{k: r[k] for k in ("status", "exterior_domains", "conditional_exterior", "constant_conflicts")},
            "tables": [dict(scope=t["scope"], rows=t["rows"]) for t in r["tables"]]}


def produce(p, geo, deadline):
    """Retain old and reverse-order fingerprints plus new table receipts."""
    from scripts.multiblock_messages import PortSession
    from scripts.automatic_blocks import evaluate
    raw, labels = geo["adapted"]["contact_document"], geo["mapping"]
    s = PortSession(raw)
    cert = s.certificate()
    selected = cert["layout"]["selected"]
    require(len(selected) == 2 and all(len(cert["blocks"][j]["ports"]) == 3 for j in selected), "scope")
    memo, runs = {}, []
    timing = Counter()
    for pins in p["queries"]:
        deadline()
        extra = {labels[x]: a for x, a in pins.items()}
        start = monotonic()
        old = evaluate(cert, extra, memo)
        timing["old"] += monotonic()-start
        start = monotonic()
        new = s.query(extra)
        timing["new"] += monotonic()-start
        same(normalize(old), normalize(new), "cache changed answer")
        runs.append(dict(answer=normalize(new), rebuilt=new["rebuilt"], old=old["rebuilt"],
                         old_sha256=digest(normalize(old))))
    tiny = PortSession(raw, capacity=1)
    for row, pins in zip(reversed(runs), reversed(p["queries"]), strict=True):
        deadline()
        reply = tiny.query({labels[x]: a for x, a in pins.items()})
        same(normalize(reply), row["answer"], "reverse answer")
        row.update(reverse=reply["rebuilt"], reverse_sha256=digest(normalize(reply)))
    return dict(certificate=cert, timings=dict(timing), runs=runs)


def main():
    """Seal the exact inputs and production before allowing the independent check."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("plan", "produce", "check"))
    ap.add_argument("--stem", type=Path, default=DEFAULT)
    args = ap.parse_args()
    start = monotonic()
    p = plan()

    def deadline():
        """Never interpret resource exhaustion as unsatisfiability."""
        require(monotonic()-start < p["seconds"], "incomplete stage")

    f, g, r, index, chk = [path(args.stem, n) for n in
        ("plan.json.gz", "geometry.json.gz", "producer.json.gz", "index.json", "check.json")]
    if args.stage == "plan":
        write_new(f, p)
        print(reference(f), len(p["queries"]))
        return
    same(p, read_report(f), "manifest drift")
    if args.stage == "produce":
        geo = geometry(p)
        write_new(g, geo)
        print(geo["mapping"], flush=True)
        write_new(r, produce(p, geo, deadline))
        deadline()
        write_new(index, {"files": [reference(v) for v in (f, g, r)], "seconds": monotonic()-start})
        print(reference(index))
        return
    from scripts.multiblock_check import verify
    same(read_report(index)["files"], [reference(v) for v in (f, g, r)], "seal changed")
    checker = path(args.stem, "checker.json")
    write_new(checker, {"index": reference(index), "source": reference(ROOT/"scripts/multiblock_check.py")})
    geo = read_report(g)
    same(geo, geometry(p), "geometry replay")
    result = verify(p, geo, read_report(r), deadline)
    deadline()
    write_new(chk, dict(status="passed", check=reference(checker), seconds=monotonic()-start, **result))
    print(reference(chk), result["totals"], result["timings"])


if __name__ == "__main__":
    main()
