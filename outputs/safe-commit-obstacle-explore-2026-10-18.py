"""Freeze and inspect one Havel-based precommitment obstruction.

This development diagnostic is not a census or a test of geometric scheduling.
All structural results are saved before independent exact coloring is called.
The exact checker uses only literal edges and anchors, never producer domains.
"""

from __future__ import annotations

import argparse
import ast
from copy import deepcopy
from datetime import datetime, timezone
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
STEM = ROOT / "outputs/safe-commit-obstacle"
DATE = "2026-10-18"
PROTOCOL = ROOT / f"outputs/safe-commit-obstacle-exploration-protocol-{DATE}.json"


def digest(value):
    """Hash stable literal JSON, independently of any producer helper."""
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def write_new(path, value):
    """Create a unique artifact; never replace an earlier attempt."""
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2).encode()
    if str(path).endswith(".gz"):
        data = gzip.compress(data, mtime=0)
    with Path(path).open("xb") as stream:
        stream.write(data)


def construct():
    """Transcribe Figure 1 H0/H1, then add one private anchor leaf per vertex.

    Each H0 has triangles (a,b,y), (c,d,z), edge yz, and edges ua,uc,vb,vd.
    Replacing disjoint K4 edges u1v1/u2v2 yields H1. Integer polylines give
    a separate inspectable drawing; they are not project mother-line history.
    """
    edges, points, polylines = [], {}, {}

    def add(a, b, bends=()):
        """Add one undirected real adjacency and its independent drawing."""
        edges.append([a, b])
        polylines[f"{a}--{b}"] = [points[a], *[list(p) for p in bends], points[b]]

    for number, shift in ((1, 0), (2, 12)):
        local = {"u": (0, 6), "v": (0, -6), "a": (-4, 2),
                 "b": (-4, -2), "y": (-1, 0), "c": (4, 2),
                 "d": (4, -2), "z": (1, 0)}
        for name, (x, y) in local.items():
            points[f"{name}{number}"] = [100 * (x + shift), 100 * y]
        for a, b in (("a", "b"), ("a", "y"), ("b", "y"),
                     ("c", "d"), ("c", "z"), ("d", "z"),
                     ("y", "z"), ("u", "a"), ("u", "c"),
                     ("v", "b"), ("v", "d")):
            add(f"{a}{number}", f"{b}{number}")
    add("u1", "u2")
    add("v1", "v2")
    add("u1", "v2", ((600, 400), (600, -400)))
    add("v1", "u2", ((0, -800), (1800, -800), (1800, 800), (1200, 800)))
    core_vertices, core_edges = list(points), deepcopy(edges)
    for vertex in core_vertices:
        x, y = points[vertex]
        points[f"p_{vertex}"] = [x + 1, y + 2]
        add(vertex, f"p_{vertex}")
    sides = ["p_u1", *core_vertices,
             *[f"p_{v}" for v in core_vertices if v != "u1"]]
    before = {"sides": sides, "lines": [
        {"id": f"L{i}", "left": a, "right": b, "kind": "separator"}
        for i, (a, b) in enumerate(edges)],
        "anchors": {f"p_{v}": 1 for v in core_vertices if v != "u1"}}
    after = deepcopy(before)
    after["anchors"]["p_u1"] = 1
    return {"core_vertices": core_vertices, "core_edges": core_edges,
            "before": before, "literal": ["p_u1", 1], "after": after,
            "drawing": {"points": points, "edge_polylines": polylines}}


def source_inventory():
    """Bind the actual local import closure, the experiment, and the paper."""
    pending = [ROOT / "scripts/quaternary_triangle_saturation_owned_contacts.py",
               Path(__file__)]
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8-sig"))):
            modules = ([node.module] if isinstance(node, ast.ImportFrom) and node.module
                       else [part.name for part in node.names]
                       if isinstance(node, ast.Import) else [])
            for module in modules:
                if module.split(".")[0] in ("scripts", "fourcolor"):
                    source = ROOT.joinpath(*module.split(".")).with_suffix(".py")
                    if source.exists():
                        pending.append(source)
    seen.add(ROOT / f"outputs/safe-commit-havel-source-{DATE}.pdf")
    return {str(path.relative_to(ROOT)).replace("\\", "/"):
            hashlib.sha256(path.read_bytes()).hexdigest() for path in sorted(seen)}


def prepare():
    """Save the complete single-input plan before mathematical evaluation."""
    construction = construct()
    protocol = {
        "version": "safe-commit-havel-precommitment-obstacle-v1",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "purpose": "One development counterexample candidate, not exhaustive search.",
        "source_url": "https://kam.mff.cuni.cz/~bernard/pub/4c4t.pdf",
        "source_reference": "Borodin et al., June 7 2013, Figure 1 page 2, Havel H0 and H1.",
        "access": "Full author PDF downloaded; Figure 1 visually inspected.",
        "construction": construction, "input_sha256": digest(construction),
        "sources": source_inventory(),
        "selected_candidate": ["p_u1", 1],
        "selection": "Fixed theoretical candidate, not geometric scheduler output.",
        "seed": None, "input_count": 1, "structural_call_count": 2,
        "structural_producer": "propagate_owned_contacts on before and after literals",
        "barrier": "Both complete structural records saved and read back before exact search.",
        "exact_queries": ["before", "after"],
        "exact_policy": "Independent raw-edge MRV DFS; no structural restrictions; full UNSAT tree.",
        "limits": {"whole_seconds_soft": 900, "exact_seconds_each_soft": 180,
                   "exact_nodes_each": 1000000},
        "scope": {"graph_planarity": "to check by explicit noncrossing polyline drawing",
                  "geometric_export_and_mother_history": "not constructed",
                  "reachable_from_standard_one_or_two_anchors": "not established",
                  "oracle_feedback_to_producer": False,
                  "full_ablation_or_scheduler_run": False},
    }
    write_new(PROTOCOL, protocol)
    print(json.dumps({"protocol": str(PROTOCOL.relative_to(ROOT)),
                      "sources": len(protocol["sources"]), "input_sha256": protocol["input_sha256"]}))


def cross(a, b, c):
    """Exact signed area for integer-coordinate segment checks."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, p):
    """Include endpoints in exact collinear segment containment."""
    return cross(a, b, p) == 0 and all(min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in (0, 1))


def drawing_check(construction):
    """Verify every polyline pair intersects only at a shared graph endpoint."""
    drawing = construction["drawing"]
    records = []
    for edge, points in drawing["edge_polylines"].items():
        for i, (a, b) in enumerate(zip(points, points[1:])):
            records.append((edge, i, a, b))
    intersections = []
    for (e, i, a, b), (f, j, c, d) in itertools.combinations(records, 2):
        ca, cb, cc, cd = cross(a, b, c), cross(a, b, d), cross(c, d, a), cross(c, d, b)
        intersect = ((ca * cb < 0 and cc * cd < 0)
                     or any((on_segment(a, b, c), on_segment(a, b, d),
                             on_segment(c, d, a), on_segment(c, d, b))))
        if not intersect:
            continue
        common = set(map(tuple, (a, b))) & set(map(tuple, (c, d)))
        allowed_points = ({tuple(drawing["points"][v])
                           for v in set(e.split("--")) & set(f.split("--"))}
                          if e != f else common if abs(i - j) == 1 else set())
        overlap = ca == cb == cc == cd == 0 and len({tuple(p) for p in (a, b, c, d)
                   if on_segment(a, b, p) and on_segment(c, d, p)}) > 1
        if not common or not common <= allowed_points or overlap:
            intersections.append({"edges": [e, f], "segments": [i, j]})
    return {"passed": not intersections, "illegal_intersections": intersections,
            "integer_segments": len(records), "vertices": len(drawing["points"])}


def exact(document, node_limit, seconds):
    """Find a witness or exhaust every locally legal branch using raw edges."""
    sides = list(document["sides"])
    adjacency = {v: set() for v in sides}
    for edge in document["lines"]:
        if edge["kind"] == "separator":
            a, b = edge["left"], edge["right"]
            adjacency[a].add(b)
            adjacency[b].add(a)
    assigned = dict(document.get("anchors", {}))
    start, nodes = time.monotonic(), 0

    def visit():
        """Branch by MRV, retaining all children when no witness exists."""
        nonlocal nodes
        nodes += 1
        if nodes > node_limit or time.monotonic() - start > seconds:
            raise TimeoutError("exact resource bound reached")
        if any(a in assigned and b in assigned and assigned[a] == assigned[b]
               for a in sides for b in adjacency[a]):
            return None, {"leaf": "edge-conflict"}
        if len(assigned) == len(sides):
            return dict(assigned), {"leaf": "witness"}
        domains = {v: [c for c in range(1, 5) if all(assigned.get(u) != c for u in adjacency[v])]
                   for v in sides if v not in assigned}
        vertex = min(domains, key=lambda v: (len(domains[v]), -len(adjacency[v]), sides.index(v)))
        colors = domains[vertex]
        record = {"vertex": vertex, "colors": colors, "children": []}
        for color in colors:
            assigned[vertex] = color
            witness, child = visit()
            del assigned[vertex]
            record["children"].append({"color": color, "proof": child})
            if witness is not None:
                return witness, record
        return None, record

    try:
        witness, tree = visit()
        return {"status": "SAT" if witness else "UNSAT", "witness": witness,
                "proof": None if witness else tree, "nodes": nodes,
                "seconds": time.monotonic() - start}
    except TimeoutError as error:
        return {"status": "UNKNOWN", "reason": str(error), "nodes": nodes,
                "seconds": time.monotonic() - start}


def verify_exact(document, result):
    """Replay all branches independently, without selecting or searching."""
    edges = [(e["left"], e["right"]) for e in document["lines"] if e["kind"] == "separator"]
    fixed = dict(document.get("anchors", {}))
    if result["status"] == "SAT":
        witness = result["witness"]
        return (set(witness) == set(document["sides"]) and
                all(type(c) is int and c in range(1, 5) for c in witness.values()) and
                all(witness[v] == c for v, c in fixed.items()) and
                all(witness[a] != witness[b] for a, b in edges))
    if result["status"] != "UNSAT":
        return False

    def walk(node, values):
        """Check local domains and exact branch coverage, not producer choices."""
        if "leaf" in node:
            return node["leaf"] == "edge-conflict" and any(
                a in values and b in values and values[a] == values[b] for a, b in edges)
        v = node["vertex"]
        if v not in document["sides"] or v in values:
            return False
        neighbors = [b if a == v else a for a, b in edges if v in (a, b)]
        allowed = [c for c in range(1, 5) if all(values.get(u) != c for u in neighbors)]
        return (node["colors"] == allowed and [x["color"] for x in node["children"]] == allowed
                and all(walk(x["proof"], {**values, v: x["color"]}) for x in node["children"]))
    return walk(result["proof"], fixed)


def run():
    """Evaluate the frozen graph, preserving the structural/oracle barrier."""
    started = time.monotonic()
    plan = json.loads(PROTOCOL.read_text(encoding="utf-8"))
    if plan["sources"] != source_inventory() or plan["input_sha256"] != digest(construct()):
        raise ValueError("Frozen source or input drift")
    construction = plan["construction"]
    drawing = drawing_check(construction)
    from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts
    produced = {name: propagate_owned_contacts(construction[name]) for name in ("before", "after")}
    producer_path = ROOT / f"outputs/safe-commit-obstacle-structure-{DATE}.json.gz"
    write_new(producer_path, {"protocol_sha256": hashlib.sha256(PROTOCOL.read_bytes()).hexdigest(),
                              "input_sha256": plan["input_sha256"], "records": produced})
    saved = json.loads(gzip.decompress(producer_path.read_bytes()))
    if saved["records"] != produced:
        raise ValueError("Structural barrier readback mismatch")
    limits = plan["limits"]
    checked = {name: exact(construction[name], limits["exact_nodes_each"],
                           limits["exact_seconds_each_soft"]) for name in ("before", "after")}
    verification = {name: verify_exact(construction[name], checked[name]) for name in checked}
    core = set(construction["core_vertices"])
    edge_set = {frozenset(e) for e in construction["core_edges"]}
    triangles = [list(vs) for vs in itertools.combinations(construction["core_vertices"], 3)
                 if all(frozenset(e) in edge_set for e in itertools.combinations(vs, 2))]
    result = {"protocol_sha256": saved["protocol_sha256"], "input_sha256": plan["input_sha256"],
              "sources_unchanged": plan["sources"] == source_inventory(),
              "structure_artifact": str(producer_path.relative_to(ROOT)),
              "structure_sha256": hashlib.sha256(producer_path.read_bytes()).hexdigest(),
              "producer_before_exact_barrier": True, "oracle_feedback_to_producer": False,
              "drawing": drawing, "triangles": triangles,
              "triangles_vertex_disjoint": all(not set(a) & set(b) for a, b in itertools.combinations(triangles, 2)),
              "core_vertices": len(core), "core_edges": len(edge_set),
              "vertices": len(construction["before"]["sides"]), "edges": len(construction["before"]["lines"]),
              "structure": {name: {"status": value["status"], "domains": value["domains"],
                                       "binary_revisions": value["revisions"]} for name, value in produced.items()},
              "exact": checked, "exact_certificates_verified": verification,
              "counterexample_to_arbitrary_precommitment_trial_safety":
              checked["before"]["status"] == "SAT" and checked["after"]["status"] == "UNSAT"
              and produced["after"]["status"] == "underdetermined" and all(verification.values()),
              "full_geometric_policy_counterexample": False,
              "wall_seconds": time.monotonic() - started}
    result["within_whole_soft_limit"] = result["wall_seconds"] <= limits["whole_seconds_soft"]
    path = ROOT / f"outputs/safe-commit-obstacle-exploration-{DATE}.json"
    write_new(path, result)
    print(json.dumps({"result": str(path.relative_to(ROOT)), "structure": {k: v["status"] for k, v in produced.items()},
                      "exact": {k: v["status"] for k, v in checked.items()}, "verified": verification,
                      "drawing_passed": drawing["passed"], "seconds": result["wall_seconds"]}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "run"))
    args = parser.parse_args()
    {"prepare": prepare, "run": run}[args.stage]()
