"""Static verification of a simple dual facial cycle with a ternary obstruction.

Each stage reconstructs the frozen plan. Geometry is sealed before exact
color enumeration. No online decision or coloring procedure runs here.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.cofacial_star import (
    DEFAULT, F, K, adapt_exported_geometry, audit_geometry, build_whole_lines,
    check_segments, counts, cycle, digest, drawings, manifest, path, read_report,
    reference, require, same, shore_pair, write_new,
)

STEM = ROOT / "outputs/cofacial-pentagon-2026-12-23"
PRIOR = path(DEFAULT, "check.json")
P, Q, U, V = (660, 130), (580, 300), (665, 200), (642, 297)


def plan():
    """Bind all labels, directions and original sources in a portable manifest."""
    doc = drawings()[1][1]
    doc["strokes"].extend([{"a": list(P), "b": list(U)}, {"a": list(V), "b": list(Q)}])
    sources = manifest()["sources"]
    for file in [Path(__file__), ROOT/"docs/COFACIAL_PENTAGON_PROTOCOL-2026-12-23.md", PRIOR]:
        ref = reference(file)
        sources[ref["path"]] = ref["sha256"]
    require(len(doc["strokes"]) == 17, "unexpected base drawing")
    return {"version": "facial-pentagon-v1", "drawing": doc, "sources": sources,
            "prefix_hashes": [digest(dict(doc, strokes=doc["strokes"][:n])) for n in range(18)],
            "seed": None, "anchors": {"p_r": 1, "r": 2}, "terminals": ["h", "a", "p_b"],
            "soft_seconds": 180, "node_seconds": 60, "raw_limit": 4**8}


def hand(doc):
    """Split the two parent segments by exact midpoint arithmetic, then check them."""
    n = len(doc["strokes"])
    edges = cycle([(0, 0), (900, 0), (900, 600), (0, 600)])
    for i, s in enumerate(doc["strokes"]):
        u, v = tuple(s["a"]), tuple(s["b"])
        w = P if i == 9 and n >= 16 else Q if i == 5 and n >= 17 else None
        if w is not None:
            require(all(a+b == 2*c for a, b, c in zip(u, v, w)), "not an exact midpoint")
            edges.extend([(u, w), (w, v)])
        else:
            edges.append((u, v))
    check_segments(edges)
    return counts(edges)


def identify(data, outer, inner):
    """Independently identify sides and check that the five sectors are distinct."""
    rows = data["atomic_edge_provenance"]
    names = {"p_r": outer, "r": inner}
    for known, unknown, index in [("r", "a", 0), ("r", "b", 1), ("r", "c", 2), ("r", "d", 3),
                                   ("a", "h", 4), ("b", "p_b", 13), ("b", "y", 15), ("b", "z", 16)]:
        contact = shore_pair(rows, index)
        require(len(contact) == 2 and names[known] in contact, "wrong named shore")
        names[unknown], = contact - {names[known]}
    require(len(set(names.values())) == len(data["side_order"]) == 10, "wrong face count")
    facts = [(x, y) for l, r in combinations(("rh", "ac", "bd"), 2) for x in l for y in r]
    facts += [("r", "p_r"), ("b", "p_b"), ("y", "a"), ("y", "b"), ("y", "p_b"),
              ("z", "h"), ("z", "b"), ("z", "p_b")]
    expected = {frozenset((names[x], names[y])) for x, y in facts}
    all_real = {frozenset((e["left_side"], e["right_side"])) for e in rows}
    require(expected == all_real and len(expected) == 20, "incorrect full adjacency")
    center, = [v for v in data["vertex_contacts"] if v["point"] == list(F)]
    inverse = {v: k for k, v in names.items()}
    order = [inverse["S"+str(data["geometry"]["faceOfDart"][dart])]
             for dart in center["real_outgoing_darts_ccw"]]
    face = ["h", "z", "p_b", "y", "a"]
    require(order in [s[i:]+s[:i] for s in (face, face[::-1]) for i in range(5)], "not a facial pentagon")
    require(all((frozenset((names[x], names[y])) in expected) == (j-i in (1, 4))
                for (i, x), (j, y) in combinations(enumerate(order), 2)), "unexpected chord")
    return {"mapping": names, "simple_edges": facts, "dual_cycle": order, "vertex": list(F),
            "incident_darts": center["real_outgoing_darts_ccw"], "point_only": center["globally_point_only_pairs"]}


def geometry(frozen):
    """Verify all 18 geometry prefixes and capture the final contact document."""
    doc = frozen["drawing"]
    batch = [{"key": key, "document": dict(doc, strokes=doc["strokes"][:i])}
             for i, key in enumerate(frozen["prefix_hashes"])]
    proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
         input=json.dumps({"cases": batch}), capture_output=True, text=True, encoding="utf-8",
         timeout=frozen["node_seconds"], check=True)
    result = json.loads(proc.stdout)
    require(len(result["results"]) == 18 and not result["coloring_performed"], "geometry export")
    prefixes = []
    for n, (entry, src) in enumerate(zip(result["results"], batch)):
        require(entry["key"] == src["key"] and entry["status"] == "geometry_ok"
                and not entry["coloring_performed"], "bad exported geometry")
        g = entry["geometry"]
        source = hand(src["document"])
        same(source, g["original"], "original graph mismatch")
        faces = source["edges"] - source["vertices"] + source["components"] + 1
        require(faces == len(g["faces"]) == 2+sum(i <= n for i in (4, 8, 10, 11, 12, 15, 16, 17)),
                "unexpected face split")
        model = build_whole_lines(g)
        dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
        outer, inner = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(outer == "S"+str(g["outerFace"]) and outer != inner, "frame direction")
        data = adapt_exported_geometry(g, anchors={outer: 1, inner: 2}, drawing=src["document"])
        audit, edges = audit_geometry(g, data)
        require(audit["passed"] and audit["faces"] == faces, "geometry audit")
        prefixes.append({"strokes": n, "original": source, "faces": faces, "audit": audit,
                         "geometry_sha256": digest(g), "distinct_pairs": len(edges)})
    return {"prefixes": prefixes, "identification": identify(data, outer, inner), "final": data}


def exact(frozen, geo):
    """Project all labelled proper colorings on real edges and verify each lift."""
    raw = geo["final"]["contact_document"]
    sides = raw["sides"]
    names = geo["identification"]["mapping"]
    loc = {v: sides.index(s) for v, s in names.items()}
    ports = [loc[v] for v in frozen["terminals"]]
    edges = {tuple(sorted((sides.index(e["left"]), sides.index(e["right"]))))
             for e in raw["lines"] if e["kind"] == "separator"}
    choices = [(raw["anchors"][v],) if v in raw["anchors"] else K for v in sides]
    words = []
    for n, w in enumerate(product(*choices), 1):
        if all(w[i] != w[j] for i, j in edges):
            words.append(w)
    require(n == frozen["raw_limit"] and len(words) == 120, "literal census")
    # The prior data is read only after complete independent enumeration.
    prior = read_report(PRIOR)
    old = prior["triples"]["oct"]
    base_order = [dict((s, v) for v, s in prior["identities"]["oct"]["mapping"].items())[s]
                  for s in old["sides"]]
    lifts = Counter(tuple(w[loc[v]] for v in base_order) for w in words)
    require(prior["status"] == "passed" and set(lifts) == {tuple(w) for w in old["words"]}, "extension lost")
    for w, number in lifts.items():
        labels = dict(zip(base_order, w))
        require(number == 1+int(labels["p_b"] in (labels["a"], labels["h"])), "wrong lift count")
    actual = {tuple(w[i] for i in ports) for w in words}
    pairs = list(combinations(range(3), 2))
    proof = {p: {} for p in pairs}
    for i, w in enumerate(words):
        for j, k in pairs:
            proof[j, k].setdefault((w[ports[j]], w[ports[k]]), i)
    join = {t for t in product(K, repeat=3) if all((t[j], t[k]) in proof[j, k] for j, k in pairs)}
    compatible = [{(w[i], w[loc["b"]]) for w in words} for i in ports]
    filtered = {t for t in join if any(all((u, q) in p for u, p in zip(t, compatible)) for q in K)}
    require(len(join) == 36 and len(actual) == 30 and filtered == actual
            and join-actual == set(permutations((1, 3, 4))), "wrong ternary support")
    return {"side_order": sides, "raw_scanned": n, "word_count": len(words), "words": words,
            "lifts": sorted(Counter(lifts.values()).items()), "terminal_labels": frozen["terminals"],
            "pair_order": pairs, "pair_counts": [len(proof[p]) for p in pairs],
            "pair_witnesses": [[{"pair": key, "word_id": i} for key, i in sorted(proof[p].items())]
                               for p in pairs],
            "pair_join_count": len(join), "true_count": len(actual), "true_support": sorted(actual),
            "common_b_filter_exact": True, "spurious": sorted(join-actual)}


def main():
    """Perform one bound stage with exclusive output and an explicit time cap."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "geometry", "check"))
    parser.add_argument("--stem", type=Path, default=STEM)
    args = parser.parse_args()
    started = monotonic()
    stem, stage = args.stem.resolve(), args.stage
    frozen = plan()
    manifest_file, geometry_file = path(stem, "plan.json.gz"), path(stem, "geometry.json.gz")
    if stage == "prepare":
        write_new(manifest_file, frozen)
        print(reference(manifest_file))
        return 0
    same(read_report(manifest_file), frozen, "plan mismatch")
    out = geometry_file if stage == "geometry" else path(stem, "check.json")
    require(not out.exists(), "fresh stem required")
    report = {"status": "incomplete", "stage": stage, "plan": reference(manifest_file), "seed": None}
    try:
        geo = geometry(frozen)
        if stage == "geometry":
            report["data"] = geo
        else:
            prior = read_report(geometry_file)
            require(prior["status"] == "passed" and prior["plan"] == report["plan"], "incomplete geometry")
            same(prior["data"], geo, "geometry mismatch")
            report.update(geometry=reference(geometry_file), identification=geo["identification"],
                          prefix_count=len(geo["prefixes"]), final=geo["prefixes"][-1], exact=exact(frozen, geo))
        report["status"] = "passed"
    except (ValueError, AssertionError) as exc:
        print("verification mismatch:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    except (MemoryError, TimeoutError, subprocess.TimeoutExpired) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    report["seconds"] = monotonic()-started
    if report["seconds"] > frozen["soft_seconds"]:
        report.update(status="unknown", reason="soft limit")
    write_new(out, report)
    same(read_report(out), report, "readback")
    print(report["status"], reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
