"""Seal the geometry of three nested rectangular maps and check static projections."""

from argparse import ArgumentParser
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.cofacial_star import (
    adapt_exported_geometry, audit_geometry, build_whole_lines, check_segments, counts,
    cycle, digest, manifest, path, read_report, reference, require, same, shore_pair, write_new,
)

STEM = ROOT / "outputs/tree-arity-drawing-2026-12-23"
K = (1, 2, 3, 4)


def rectangle(a, b, c, d):
    """Return the four source segments of a clockwise screen-space rectangle."""
    return cycle([(a, b), (c, b), (c, d), (a, d)])


def family(m):
    """Pair each ordered rectangle with its intended parent and child faces."""
    blocks = [("r" if i == 1 else f"v{i-1}", f"v{i}",
               rectangle(50*i, 60*i, 900-50*i, 600-60*i)) for i in range(1, m+1)]
    for i in range(1, m+1):
        for j, x in enumerate([230, 420, 610][:2+(i == m)], 1):
            blocks.append((f"v{i}", f"L{i}_{j}", rectangle(x, 60*i+15, x+40, 60*i+45)))
    strokes = [{"a": list(a), "b": list(b)} for _, _, rect in blocks for a, b in rect]
    doc = {"schemaVersion": 1, "frame": {"width": 900, "height": 600}, "strokes": strokes}
    return {"m": m, "drawing": doc, "target": [[u, v] for u, v, _ in blocks],
            "hashes": [digest(dict(doc, strokes=strokes[:n])) for n in range(len(strokes)+1)]}


def plan():
    """Bind all source files, deterministic histories and limits before exporting."""
    files = manifest()["sources"]
    for file in (Path(__file__), ROOT / "docs/TREE_ARITY_DRAWING_PROTOCOL-2026-12-23.md"):
        ref = reference(file)
        files[ref["path"]] = ref["sha256"]
    return {"version": "tree-arity-drawing-v1", "sources": files, "seed": None,
            "families": [family(m) for m in (1, 2, 3)], "soft_seconds": 180,
            "node_seconds": 60, "dfs_nodes": 2000000, "anchors": {"S0": 1, "S1": 2}}


def identify(data, spec, n):
    """Use only frame orientation and polygon incidence to label each prefix."""
    m = spec["m"]
    rows = data["atomic_edge_provenance"]
    names = {"p_r": "S0", "r": "S1"}
    target = {frozenset(("S0", "S1"))}
    require(shore_pair(rows, None) in target, "frame")
    for j, (u, v) in enumerate(spec["target"]):
        if 4*j >= n:
            break
        pairs = {shore_pair(rows, k) for k in range(4*j, min(n, 4*j+4))}
        require(len(pairs) == 1, "polygon sides")
        pair = pairs.pop()
        if 4*j+4 > n:
            require(pair == {names[u]}, "open primal path must be a bridge forest")
        else:
            require(len(pair) == 2 and names[u] in pair, "parent incidence")
            names[v], = pair - {names[u]}
            target.add(pair)
    raw = data["contact_document"]
    require(len(names) == len(raw["sides"]) and set(names.values()) == set(raw["sides"]), "face identity")
    actual = {frozenset((e["left"], e["right"])) for e in raw["lines"]
              if e["kind"] == "separator" and e["left"] != e["right"]}
    require(actual == target and len(actual) == len(names)-1, "simple dual")
    degrees = {v: sum(s in edge for edge in actual) for v, s in names.items()}
    if n == len(spec["drawing"]["strokes"]):
        require(all(degrees[f"v{i}"] == 4 for i in range(1, m+1)), "internal degree")
        require(sum(v.startswith("L") and d == 1 for v, d in degrees.items()) == 2*m+1, "leaves")
    return {"mapping": names, "degrees": degrees, "simple_edges": sorted(sorted(p) for p in actual)}


def geometry(frozen, deadline):
    """Audit all 87 ordered prefixes in three independent exporter batches."""
    families = []
    for spec in frozen["families"]:
        doc = spec["drawing"]
        segments = rectangle(0, 0, 900, 600) + [(tuple(e["a"]), tuple(e["b"])) for e in doc["strokes"]]
        check_segments(segments)
        inputs = [{"key": key, "document": dict(doc, strokes=doc["strokes"][:i])}
                  for i, key in enumerate(spec["hashes"])]
        proc = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
                              input=json.dumps({"cases": inputs}), capture_output=True,
                              text=True, encoding="utf-8", check=True, timeout=frozen["node_seconds"])
        batch = json.loads(proc.stdout)
        require(len(batch["results"]) == len(inputs) and not batch["coloring_performed"], "batch")
        prefixes = []
        for n, (item, source) in enumerate(zip(batch["results"], inputs)):
            deadline()
            require(item["key"] == source["key"] and item["status"] == "geometry_ok"
                    and not item["coloring_performed"], "geometry " + str(n))
            g = item["geometry"]
            original = counts(segments[:4+n])
            same(original, g["original"], "source counts")
            faces = original["edges"]-original["vertices"]+original["components"]+1
            require(faces == len(g["faces"]) == 2+n//4, "closed polygons")
            model = build_whole_lines(g)
            dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
            require(g["outerFace"] == 0 and [model.plane_map.face_of_dart[i]
                    for i in (dart, dart ^ 1)] == [0, 1], "frame orientation")
            data = adapt_exported_geometry(g, anchors=frozen["anchors"], drawing=source["document"])
            audit, edges = audit_geometry(g, data)
            require(audit["passed"] and audit["faces"] == faces and len(edges) == faces-1, "audit")
            raw = data["contact_document"]
            prefixes.append({"strokes": n, "raw": raw, "raw_sha256": digest(raw), "audit": audit,
                             "geometry_sha256": digest(g), "original": original, **identify(data, spec, n)})
        families.append({"m": spec["m"], "prefixes": prefixes})
    require(sum(len(f["prefixes"]) for f in families) == 87, "missing prefix")
    return families


def forbidden(m, parent=2):
    """List the predicted absent leaf words separately from raw enumeration."""
    for a, b, c in permutations(k for k in K if k != parent):
        if m == 1:
            yield (a, b, c)
        else:
            for tail in forbidden(m-1, c):
                yield (a, b) + tail


def project(spec, final, limit, deadline):
    """Enumerate full words using raw edges, then compare their leaf projections."""
    raw, m = final["raw"], spec["m"]
    sides = raw["sides"]
    require(raw["anchors"] == {"S0": 1, "S1": 2} and not raw["states"], "premises")
    previous = [[] for _ in sides]
    for line in raw["lines"]:
        if line["kind"] == "separator" and line["left"] != line["right"]:
            i, j = sorted((sides.index(line["left"]), sides.index(line["right"])))
            previous[j].append(i)
    leaves = [final["mapping"][v] for _, v in spec["target"] if v.startswith("L")]
    indices = [sides.index(v) for v in leaves]
    support = set()
    nodes = solutions = 0

    def visit(word):
        """Reject only actual monochromatic separator pairs with both ends known."""
        nonlocal nodes, solutions
        nodes += 1
        if nodes > limit:
            raise TimeoutError("node budget")
        if not nodes % 4096:
            deadline()
        i = len(word)
        if i == len(sides):
            solutions += 1
            support.add(tuple(word[j] for j in indices))
            return
        pin = raw["anchors"].get(sides[i])
        for c in (K if pin is None else (pin,)):
            if all(word[j] != c for j in previous[i]):
                visit(word + (c,))

    visit(())
    k = len(leaves)
    absent = sorted(set(product(K, repeat=k))-support)
    counts_by_deletion = [len({w[:i]+w[i+1:] for w in support}) for i in range(k)]
    require(k == 2*m+1 and solutions == 3**(3*m+1), "complete word count")
    require(len(absent) == 6**m and absent == sorted(forbidden(m)), "absent words")
    require(counts_by_deletion == [4**(k-1)]*k, "proper projection")
    return {"m": m, "nodes": nodes, "raw_sha256": final["raw_sha256"], "leaves": leaves,
            "solutions": solutions, "total": 4**k, "supported": len(support), "failed": len(absent),
            "absent": [list(w) for w in absent], "deletion_sizes": counts_by_deletion}


def main():
    """Seal a plan and geometry before a separate exact static check."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "geometry", "check"))
    parser.add_argument("--stem", type=Path, default=STEM)
    args = parser.parse_args()
    stem = args.stem.resolve()
    started = monotonic()
    frozen = plan()
    pf, gf = path(stem, "plan.json"), path(stem, "geometry.json.gz")
    if args.stage == "prepare":
        write_new(pf, frozen)
        print(reference(pf))
        return 0
    same(read_report(pf), frozen, "source or input drift")
    out = gf if args.stage == "geometry" else path(stem, "check.json")
    require(not out.exists(), "use a fresh output")
    report = {"stage": args.stage, "plan": reference(pf), "status": "incomplete", "decisions": False}

    def deadline():
        """A soft timeout is inconclusive."""
        if monotonic()-started > frozen["soft_seconds"]:
            raise TimeoutError("stage time")

    try:
        if args.stage == "geometry":
            report.update(families=geometry(frozen, deadline), coloring_performed=False)
        else:
            saved = read_report(gf)
            require(saved["status"] == "passed" and saved["plan"] == report["plan"], "geometry seal")
            same(geometry(frozen, deadline), saved["families"], "geometry replay")
            report.update(geometry=reference(gf), cases=[])
            for spec, family in zip(frozen["families"], saved["families"]):
                case = project(spec, family["prefixes"][-1], frozen["dfs_nodes"], deadline)
                report["cases"].append(case)
                print({k: v for k, v in case.items() if k != "absent"})
        deadline()
        report["status"] = "passed"
    except (TimeoutError, MemoryError, subprocess.TimeoutExpired) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (ValueError, AssertionError) as exc:
        report.update(status="disagreement", reason=str(exc))
    report["seconds"] = monotonic()-started
    write_new(out, report)
    same(read_report(out), report, "report readback")
    print(report["status"], report.get("reason", ""), reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
