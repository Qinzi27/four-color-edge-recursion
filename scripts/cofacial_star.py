"""Seal two geometric three-terminal examples and audit the archived runs.

The first two stages consume no exact answers. The final stage checks the
entire sealed index before any raw enumeration or DFS is allowed.
"""

from argparse import ArgumentParser
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.octahedron_drawing import cycle, drawing, shore_pair
from scripts.private_leaf_drawing import check_segments, counts
from scripts.run_octahedron_trajectory import (
    MANIFEST, adapt_exported_geometry, audit_geometry, build_whole_lines, checksum,
    digest, path, read_report, reference, require, same, write_new,
)

DEFAULT = ROOT / "outputs/cofacial-star-2026-12-23"
K = (1, 2, 3, 4)
O, F = (450, 255), (580, 190)
PROTOCOL = ROOT / "docs/COFACIAL_STAR_PROTOCOL-2026-12-23.md"


def drawings():
    """Return the two explicit ordered drawings without color metadata."""
    segments = cycle([(80, 60), (820, 60), (450, 560)])
    for u, v in [((355, 160), (435, 135)), ((510, 155), (561, 278)), ((451, 389), (355, 294))]:
        segments += cycle([O, u, v])
    cube = drawing()
    star = dict(cube, strokes=[{"a": list(u), "b": list(v)} for u, v in segments])
    leaf = [{"a": list(u), "b": list(v)} for u, v in cycle([F, (665, 200), (642, 297)])]
    return [("star", star, ["a", "b", "c"], "x"), ("oct", dict(cube, strokes=cube["strokes"][:12]+leaf),
                                                   ["h", "a", "p_b"], "b")]


def manifest():
    """Bind all inputs, conditions, sources and budgets before making calls."""
    files = read_report(MANIFEST)["source_sha256"]
    require(len(files) == 357, "wrong parent inventory")
    for name, sha in files.items():
        require(checksum(ROOT / name) == sha, "parent source drift " + name)
    for file in [MANIFEST, PROTOCOL, Path(__file__), ROOT/"scripts/restart-geometry.mjs", ROOT/"web/engine.js",
                 ROOT/"docs/OCTAHEDRON_DRAWING_PROTOCOL-2026-12-23.md"] + [
                 ROOT / f"scripts/{name}.py" for name in ("run_private_leaf_frame", "private_leaf_drawing",
                 "octahedron_drawing", "run_octahedron_trajectory", "check_octahedron_trajectory",
                 "check_quaternary_nogood_ablation", "exact_extendibility_oracle")]:
        ref = reference(file)
        files[ref["path"]] = ref["sha256"]
    families, cases = {}, []
    for family, doc, terminals, neighbor in drawings():
        n = len(doc["strokes"])
        families[family] = {"drawing": doc, "terminals": terminals, "neighbor": neighbor}
        for length, control, extra in ([(i, "prefix", {}) for i in range(n+1)] +
                [(n, "pivot", {terminals[0]: c}) for c in K] +
                [(n, "triple", dict(zip(terminals, [1, 3, 4])))]):
            cases.append({"family": family, "strokes": length, "mode": "off", "id": len(cases),
                          "control": control, "extra": extra,
                          "input_sha256": digest(dict(doc, strokes=doc["strokes"][:length]))})
    require(len(cases) == 39, "wrong case count")
    return {"version": "cofacial-star-v1", "sources": files, "seed": None, "node_limit": 1000000,
            "soft_seconds": 600, "node_seconds": 60, "step_limit": 17, "families": families, "cases": cases}


def mapping(family, data, outer, inner):
    """Identify faces solely from oriented frame sides and original strokes."""
    rows = data["atomic_edge_provenance"]
    names = {"r": inner, "p_r": outer}

    def next_face(name, known, indices):
        """A separating segment names the other face once one shore is known."""
        contacts = {shore_pair(rows, i) for i in indices}
        require(len(contacts) == 1, "inconsistent polygon contact")
        pair = contacts.pop()
        require(len(pair) == 2 and names[known] in pair, "missing polygon incidence")
        names[name], = pair - {names[known]}

    if family == "star":
        next_face("x", "r", range(3))
        for i, v in enumerate("abc"):
            next_face(v, "x", range(3+3*i, 6+3*i))
        target = [("r", "x")] + [("x", v) for v in "abc"]
        origin, expected = O, ["a", "x", "b", "x", "c", "x"]
        point = list(combinations("abc", 2))
    else:
        for i, v in enumerate("abcd"):
            next_face(v, "r", [i])
        next_face("h", "a", [4])
        next_face("p_b", "b", range(12, 15))
        target = [(x, y) for l, r in combinations(("rh", "ac", "bd"), 2) for x in l for y in r]
        target.append(("b", "p_b"))
        origin, expected = F, ["h", "a", "b", "p_b", "b"]
        point = [("h", "p_b"), ("a", "p_b")]
    target.append(("p_r", "r"))
    require(set(names.values()) == set(data["side_order"]) and len(set(names.values())) == len(names),
            "face labels are not a bijection")
    actual = {frozenset((e["left_side"], e["right_side"])) for e in rows}
    require(actual == {frozenset((names[x], names[y])) for x, y in target}, "incorrect simple dual")
    # This checks cofaciality in the full dual, not merely its simple reduction.
    vertex, = [v for v in data["vertex_contacts"] if v["point"] == list(origin)]
    g = data["geometry"]
    inverse = {v: k for k, v in names.items()}
    order = [inverse["S"+str(g["faceOfDart"][d])] for d in vertex["real_outgoing_darts_ccw"]]
    require(order in [seq[i:]+seq[:i] for seq in (expected, expected[::-1]) for i in range(len(seq))],
            "incorrect real sector cycle")
    require({frozenset(x) for x in vertex["globally_point_only_pairs"]} ==
            {frozenset((names[x], names[y])) for x, y in point}, "point contact error")
    return {"mapping": names, "vertex": list(origin), "dual_walk": order, "simple_edges": target,
            "point_only": point, "geometry_sha256": digest(g)}


def geometries(plan):
    """Check integer source incidences, independent face counts and sector orders."""
    docs, expected, ident = {}, {}, {}
    for family, item in plan["families"].items():
        doc = item["drawing"]
        frame = cycle([(0, 0), (900, 0), (900, 600), (0, 600)])
        lines = frame + [(tuple(s["a"]), tuple(s["b"])) for s in doc["strokes"]]
        check_segments(lines)
        for i in range(len(doc["strokes"])+1):
            d = dict(doc, strokes=doc["strokes"][:i])
            docs[digest(d)] = d
            expected[family, i] = counts(lines[:4+i])
    batch = subprocess.run(["node", "scripts/restart-geometry.mjs"], cwd=ROOT,
             input=json.dumps({"cases": [{"key": k, "document": d} for k, d in docs.items()]}),
             capture_output=True, text=True, encoding="utf-8", timeout=plan["node_seconds"], check=True)
    export = json.loads(batch.stdout)
    require(export["coloring_performed"] is False and len(export["results"]) == len(docs), "bad batch")
    maps = {}
    for key, row in zip(docs, export["results"]):
        require(row["key"] == key and row["status"] == "geometry_ok" and not row["coloring_performed"],
                "bad geometry")
        maps[key] = row["geometry"]
    cases = []
    for spec in plan["cases"]:
        family, n, key = spec["family"], spec["strokes"], spec["input_sha256"]
        doc, g = docs[key], maps[key]
        original = expected[family, n]
        same(original, g["original"], "real graph count mismatch")
        euler = original["edges"] - original["vertices"] + original["components"] + 1
        split = [3, 6, 9, 12] if family == "star" else [4, 8, 10, 11, 12, 15]
        require(euler == len(g["faces"]) == 2+sum(s <= n for s in split), "wrong number of regions")
        model = build_whole_lines(g)
        dart = next(l for l in model.lines if l["id"] == "frame")["spans"][0]["dart"]
        outer, inner = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
        require(outer == "S"+str(g["outerFace"]) and outer != inner, "frame direction")
        pins = {outer: 1, inner: 2}
        if spec["extra"]:
            pins.update({ident[family]["mapping"][v]: c for v, c in spec["extra"].items()})
        data = adapt_exported_geometry(g, anchors=pins, drawing=doc)
        geo, edges = audit_geometry(g, data)
        require(geo["passed"] and geo["faces"] == euler, "geometry audit")
        if family == "oct" and n == 9:
            require(len(shore_pair(data["atomic_edge_provenance"], 8)) == 1, "expected bridge")
        if n == split[-1] and not spec["extra"]:
            ident[family] = mapping(family, data, outer, inner)
        cases.append({**spec, "audit": geo, "edges": [list(e) for e in edges], "adapted": data})
    return {"identities": ident, "cases": cases}


def produce(stem, plan, deadline):
    """Archive the exact adapted inputs before the first unmodified solver call."""
    from scripts.quaternary_nogood_ablation import solve_ablation
    inputs = geometries(plan)
    geo_file = path(stem, "inputs.json.gz")
    write_new(geo_file, inputs)
    same(read_report(geo_file), inputs, "geometry readback")
    records = []
    for row in inputs["cases"]:
        deadline()
        data, start = row["adapted"], monotonic()
        result = solve_ablation(data["contact_document"], geometry=data["geometry"], adapted=data,
                                step_limit=plan["step_limit"], mode="off")
        records.append({"id": row["id"], "seconds": monotonic()-start, "input_sha256": digest(row),
                        "result": result})
    saved = path(stem, "runs.json.gz")
    write_new(saved, records)
    same(read_report(saved), records, "run readback")
    deadline()
    index = {"files": [reference(f) for f in (path(stem, "plan.json.gz"), geo_file, saved)],
             "cases": len(records), "seconds": sum(r["seconds"] for r in records)}
    require(index["cases"] == 39, "missing production cases")
    write_new(path(stem, "index.json"), index)
    print(index)


def barrier(stem, plan):
    """Reject incomplete or changed archives before any exact query."""
    index_file = path(stem, "index.json")
    index = read_report(index_file)
    files = [path(stem, s) for s in ("plan.json.gz", "inputs.json.gz", "runs.json.gz")]
    same(index["files"], [reference(f) for f in files], "archive digest mismatch")
    geo, runs = [read_report(f) for f in files[1:]]
    same(geo, geometries(plan), "independent plan re-export")
    require(index["cases"] == len(geo["cases"]) == len(runs) == 39, "incomplete archive")
    for i, (row, record) in enumerate(zip(geo["cases"], runs)):
        require(row["id"] == record["id"] == i and digest(row) == record["input_sha256"],
                "ordered row binding")
    return reference(index_file), geo, runs


def negative(plan, row, record):
    """Independently establish UNSAT for an externally imposed three-pin control."""
    from scripts.check_quaternary_nogood_ablation import audit_ablation
    from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
    from scripts.check_octahedron_trajectory import Enumeration
    data = row["adapted"]
    raw = data["contact_document"]
    replay = audit_ablation(record["result"], raw, geometry=data["geometry"], adapted=data)
    atlas = Enumeration(raw, row["edges"])
    pins = {atlas.sides.index(v): c for v, c in raw["anchors"].items()}
    result = solve_exact(atlas.n, atlas.edges, pins, node_limit=plan["node_limit"])
    verified = verify_exact_result(atlas.n, atlas.edges, pins, result)
    if result["status"] == "unknown":
        raise TimeoutError("DFS budget")
    require(replay["passed"] and replay["mode"] == "off" and replay["initial_status"] == "conflict"
            and not replay["new_events"] and verified["conclusive"] and result["status"] == "unsat"
            and atlas.count == 0, "imposed triple mismatch")
    return {"id": row["id"], "strokes": row["strokes"], "replay": replay, "anchors": raw["anchors"],
            "sides": atlas.sides, "solutions": atlas.count, "dfs": result, "verification": verified,
            "producer_seconds": record["seconds"]}


def triples(plan, geo, records, family):
    """Project complete raw words, then test two archived matrix reconstructions."""
    spec = plan["families"][family]
    full = [row for row in geo["cases"] if row["family"] == family
            and row["strokes"] == len(spec["drawing"]["strokes"])]
    require(len(full) == 6, "missing terminal controls")
    raw = full[0]["adapted"]["contact_document"]
    sides = raw["sides"]
    edges = {tuple(sorted((sides.index(e["left"]), sides.index(e["right"]))))
             for e in raw["lines"] if e["kind"] == "separator"}
    # The enumerator does not use the producer's domains, schedule or relations.
    choices = [(raw["anchors"][v],) if v in raw["anchors"] else K for v in sides]
    words = [w for w in product(*choices) if all(w[i] != w[j] for i, j in edges)]
    names = geo["identities"][family]["mapping"]
    ports = [sides.index(names[t]) for t in spec["terminals"]]
    center = sides.index(names[spec["neighbor"]])
    actual = {tuple(w[i] for i in ports) for w in words}
    pairs = list(combinations(range(3), 2))
    witnesses = {(i, j): {} for i, j in pairs}
    for k, w in enumerate(words):
        for i, j in pairs:
            witnesses[i, j].setdefault((w[ports[i]], w[ports[j]]), k)
    joined = {t for t in product(K, repeat=3) if all((t[i], t[j]) in witnesses[i, j] for i, j in pairs)}

    def matrix(row):
        """Use initial closure, without committing any solver choices."""
        return records[row["id"]]["result"]["base"]["outcome"]["relations"]

    def contains(m, i, j, a, b):
        """Read a single pair entry of a stored relation."""
        return bool(m[i][j] & (1 << (4*(a-1)+b-1)))

    base = matrix(full[0])
    pivot = {row["extra"][spec["terminals"][0]]: matrix(row) for row in full if row["control"] == "pivot"}
    by_slice = {(a, b, c) for a, b, c in product(K, repeat=3)
                if contains(pivot[a], ports[1], ports[2], b, c)}
    by_center = {t for t in joined if any(all(contains(base, i, center, a, q)
                                     for i, a in zip(ports, t)) for q in K)}
    spurious = sorted(joined-actual)
    expected = (81, 64, 58) if family == "star" else (72, 36, 30)
    require((len(words), len(joined), len(actual)) == expected and not actual-joined
            and spurious == sorted(permutations((1, 3, 4))), "triple census mismatch")
    require(by_slice == actual == by_center, "triples not recovered")
    return {"sides": sides, "terminal_labels": spec["terminals"], "neighbor": spec["neighbor"],
            "terminal_indices": ports, "words": words, "word_count": len(words),
            "pair_counts": [len(witnesses[p]) for p in pairs], "pair_order": pairs,
            "pair_witnesses": [[{"pair": pair, "word_id": k} for pair, k in sorted(witnesses[p].items())]
                               for p in pairs],
            "join_count": len(joined), "actual_count": len(actual), "actual": sorted(actual),
            "spurious": [{"triple": t, "pair_word_ids": [witnesses[i,j][t[i],t[j]] for i,j in pairs]}
                         for t in spurious],
            "sliced": sorted(by_slice), "shared_neighbor": sorted(by_center),
            "each_tested": 64, "both_exact": True}


def verify(stem, plan, report, deadline):
    """Audit every policy state and independently compare the interface tables."""
    ref, geo, runs = barrier(stem, plan)
    from scripts.check_octahedron_trajectory import audit_case
    report.update(index=ref, identities=geo["identities"], cases=[], triples={}, totals={})
    for row, record in zip(geo["cases"], runs):
        deadline()
        case = (negative(plan, row, record) if row["control"] == "triple" else
                audit_case(plan, row, record, deadline))
        case.update(family=row["family"], control=row["control"], extra=row["extra"],
                    geometry_audit=row["audit"], original=row["adapted"]["geometry"]["original"])
        report["cases"].append(case)
        if row["control"] != "triple":
            require(case["first_loss"] is None and not case["rejections"] and
                    case["final_status"] == "solved" and case["exact_matrices"] == len(case["phases"])
                    and all(e["supported_before"] == e["selection"]["candidate_order"] for e in case["events"]),
                    "trajectory disagreement")
    for family in plan["families"]:
        report["triples"][family] = triples(plan, geo, runs, family)
        for control in ("prefix", "pivot"):
            rows = [c for c in report["cases"] if c["family"] == family and c["control"] == control]
            report["totals"][family+"_"+control] = {
                "runs": len(rows), "seconds": sum(c["producer_seconds"] for c in rows),
                "initial_solution_counts": [c["premises"][0]["solutions"] for c in rows],
                "commits": sum(len(c["events"]) for c in rows),
                "premises": sum(len(c["premises"]) for c in rows),
                "exact_phases": sum(c["exact_matrices"] for c in rows),
                "rejections": sum(c["rejections"] for c in rows),
                "first_losses": sum(c["first_loss"] is not None for c in rows)}
    require(barrier(stem, plan)[0] == ref, "archive changed during verification")
    same(plan, manifest(), "source changes during check")
    deadline()


def main():
    """Create each artifact exclusively, refusing to replace frozen evidence."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--stem", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    stem = args.stem.resolve()
    plan_file = path(stem, "plan.json.gz")
    if args.output and args.stage != "check":
        parser.error("only check accepts --output")
    started = monotonic()
    plan = manifest()

    def deadline():
        """No resource-limited result counts as success or UNSAT."""
        if monotonic() - started > plan["soft_seconds"]:
            raise TimeoutError("soft limit")

    if args.stage == "prepare":
        deadline()
        write_new(plan_file, plan)
        print(reference(plan_file), len(plan["sources"]), "sources")
        return 0
    same(read_report(plan_file), plan, "manifest drift")
    if args.stage == "produce":
        produce(stem, plan, deadline)
        return 0
    out = args.output or path(stem, "check.json")
    require(not out.exists(), "choose a fresh output")
    report = {"status": "incomplete", "plan": reference(plan_file), "seed": None,
              "oracle_feedback": False, "stage": args.stage}
    try:
        verify(stem, plan, report, deadline)
        report["status"] = "passed"
    except (TimeoutError, MemoryError, subprocess.TimeoutExpired) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (ValueError, AssertionError) as exc:
        print("disagreement:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    report["seconds"] = monotonic()-started
    write_new(out, report)
    same(read_report(out), report, "report readback")
    print(report["status"], report.get("totals", {}), reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
