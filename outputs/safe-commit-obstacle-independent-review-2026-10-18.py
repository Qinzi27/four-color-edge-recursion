"""Independently review saved obstruction evidence and safe-commit criteria.

Only saved records are read. No coloring producer or exact DFS is called.
The default output is exclusively created; use --check-only for read-only replay
or --output with a fresh filename to preserve another review artifact.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
PREFIX = "outputs/safe-commit-obstacle"
DATE = "2026-10-18"


def require(condition, message):
    """Keep validation active even if Python is invoked with optimization."""
    if not condition:
        raise ValueError(message)


def sha(path):
    """Hash exact saved bytes, including compressed artifacts."""
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def canonical(value):
    """Match the frozen input's documented canonical JSON encoding."""
    encoded = json.dumps(value, ensure_ascii=False, sort_keys=True,
                         separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def component(adjacency, start, allowed):
    """Traverse a known graph without choosing any colors."""
    seen, queue = {start}, deque([start])
    while queue:
        for neighbor in adjacency[queue.popleft()]:
            if neighbor in allowed and neighbor not in seen:
                seen.add(neighbor)
                queue.append(neighbor)
    return seen


def review_drawing(construction, edges):
    """Check drawing-to-edge identity and exact rational segment intersections."""
    drawing = construction["drawing"]
    points = {v: tuple(p) for v, p in drawing["points"].items()}
    polylines = drawing["edge_polylines"]
    require(len(set(points.values())) == len(points), "coincident graph vertices")
    require(all(type(x) is int for p in points.values() for x in p), "noninteger vertex")
    require({frozenset(k.split("--")) for k in polylines} == edges
            and len(polylines) == len(edges), "drawing differs from literal edge set")

    def determinant(a, b):
        """Compute the signed two-dimensional cross product exactly."""
        return a[0] * b[1] - a[1] * b[0]

    def subtract(a, b):
        """Subtract two integer or rational points."""
        return a[0] - b[0], a[1] - b[1]

    def on_segment(a, b, p):
        """Include endpoints in exact closed-segment containment."""
        return (determinant(subtract(b, a), subtract(p, a)) == 0
                and all(min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in (0, 1)))

    def intersection(a, b, c, d):
        """Return the sole intersection, None, or reject positive overlap."""
        r, s, w = subtract(b, a), subtract(d, c), subtract(c, a)
        denominator = determinant(r, s)
        if denominator:
            t = Fraction(determinant(w, s), denominator)
            u = Fraction(determinant(w, r), denominator)
            return ((a[0] + t * r[0], a[1] + t * r[1])
                    if 0 <= t <= 1 and 0 <= u <= 1 else None)
        if determinant(w, r):
            return None
        common = {p for p in (a, b, c, d)
                  if on_segment(a, b, p) and on_segment(c, d, p)}
        require(len(common) <= 1, "collinear segments have positive overlap")
        return next(iter(common)) if common else None

    segments = []
    for key, path in polylines.items():
        endpoints = key.split("--")
        require(tuple(path[0]) == points[endpoints[0]]
                and tuple(path[-1]) == points[endpoints[1]], "polyline endpoint mismatch")
        for i, (a, b) in enumerate(zip(path, path[1:])):
            a, b = tuple(a), tuple(b)
            require(a != b and all(type(x) is int for p in (a, b) for x in p),
                    "degenerate or noninteger segment")
            for vertex, point in points.items():
                require(not on_segment(a, b, point) or vertex in endpoints,
                        "edge passes through nonincident graph vertex")
            segments.append((key, i, a, b))
    contacts = 0
    for (e, i, a, b), (f, j, c, d) in itertools.combinations(segments, 2):
        point = intersection(a, b, c, d)
        if point is None:
            continue
        contacts += 1
        if e == f:
            require(abs(i - j) == 1 and point in {a, b} & {c, d},
                    "polyline self-intersection")
        else:
            shared = set(e.split("--")) & set(f.split("--"))
            require(point in {points[v] for v in shared}, "nonincident edge crossing")
    return {"passed": True, "vertices": len(points), "edges": len(polylines),
            "integer_segments": len(segments), "legal_segment_contacts": contacts}


def review_exact(before, after, results, edge_set):
    """Check one saved SAT witness and replay every saved UNSAT branch."""
    vertices = set(before["sides"])
    edges = [tuple(e) for e in edge_set]
    witness = results["before"]["witness"]
    require(results["before"]["status"] == "SAT" and set(witness) == vertices,
            "missing complete before witness")
    require(all(type(c) is int and 1 <= c <= 4 for c in witness.values()), "invalid witness color")
    require(all(witness[a] != witness[b] for a, b in edges), "witness edge conflict")
    require(all(witness[v] == c for v, c in before["anchors"].items()), "witness anchor conflict")
    require(results["after"]["status"] == "UNSAT", "after status is not UNSAT")
    nodes = 0

    def replay(node, partial):
        """Follow saved branches; recompute coverage directly from raw edges."""
        nonlocal nodes
        nodes += 1
        if "leaf" in node:
            require(node["leaf"] == "edge-conflict" and any(
                a in partial and b in partial and partial[a] == partial[b] for a, b in edges),
                "unjustified contradiction leaf")
            return
        vertex = node["vertex"]
        require(vertex in vertices and vertex not in partial, "invalid branching variable")
        blocked = {partial[b if a == vertex else a] for a, b in edges
                   if vertex in (a, b) and (b if a == vertex else a) in partial}
        allowed = [c for c in (1, 2, 3, 4) if c not in blocked]
        require(node["colors"] == allowed
                and [child["color"] for child in node["children"]] == allowed,
                "incomplete or extra branch coverage")
        require(all(type(child["color"]) is int for child in node["children"]),
                "branch colors must be literal integers")
        for child in node["children"]:
            replay(child["proof"], {**partial, vertex: child["color"]})

    replay(results["after"]["proof"], dict(after["anchors"]))
    require(nodes == results["after"]["nodes"], "UNSAT node total differs")
    return {"before_witness_passed": True, "after_tree_passed": True,
            "after_tree_nodes": nodes, "exact_searches": 0,
            "before_u1": witness["u1"], "before_p_u1": witness["p_u1"]}


def review():
    """Bind all inputs, check proofs, and test theorem premises on saved domains."""
    files = {"protocol": f"{PREFIX}-exploration-protocol-{DATE}.json",
             "result": f"{PREFIX}-exploration-{DATE}.json",
             "structure": f"{PREFIX}-structure-{DATE}.json.gz"}
    plan = json.loads((ROOT / files["protocol"]).read_text(encoding="utf-8"))
    result = json.loads((ROOT / files["result"]).read_text(encoding="utf-8"))
    saved = json.loads(gzip.decompress((ROOT / files["structure"]).read_bytes()))
    construction = plan["construction"]
    require(sha(ROOT / files["protocol"]) == result["protocol_sha256"]
            == saved["protocol_sha256"], "protocol binding differs")
    require(canonical(construction) == plan["input_sha256"]
            == result["input_sha256"] == saved["input_sha256"], "input binding differs")
    require(sha(ROOT / files["structure"]) == result["structure_sha256"], "structure hash differs")
    require(all(sha(ROOT / name) == value for name, value in plan["sources"].items()),
            "frozen source differs")
    before, after = construction["before"], construction["after"]
    core = set(construction["core_vertices"])
    expected_core = set()
    for number in (1, 2):
        for a, b in (("a", "b"), ("a", "y"), ("b", "y"), ("c", "d"), ("c", "z"),
                     ("d", "z"), ("y", "z"), ("u", "a"), ("u", "c"), ("v", "b"), ("v", "d")):
            expected_core.add(frozenset((f"{a}{number}", f"{b}{number}")))
    expected_core.update(map(frozenset, (("u1", "u2"), ("v1", "v2"),
                                       ("u1", "v2"), ("v1", "u2"))))
    require(expected_core == {frozenset(e) for e in construction["core_edges"]}
            and len(expected_core) == len(construction["core_edges"]), "H0/H1 transcription differs")
    vertices = set(before["sides"])
    require(vertices == core | {"p_" + v for v in core}
            and len(vertices) == len(before["sides"]), "vertex identities differ")
    edges = {frozenset((e["left"], e["right"])) for e in before["lines"]}
    require(edges == expected_core | {frozenset((v, "p_" + v)) for v in core}
            and len(edges) == len(before["lines"]), "private-leaf edge set differs")
    require(all(e["kind"] == "separator" for e in before["lines"]), "unexpected line kind")
    require(before["lines"] == after["lines"] and before["sides"] == after["sides"],
            "graph changes between premises")
    require(before["anchors"] == {"p_" + v: 1 for v in core if v != "u1"}
            and after["anchors"] == {"p_" + v: 1 for v in core}, "anchor premises differ")
    adjacency = {v: set() for v in vertices}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    # The independent project checker replays saved traces, never propagation.
    from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts
    structure = {}
    for name in ("before", "after"):
        checked = audit_saturation_contacts(construction[name], saved["records"][name])
        require(checked["status"] == result["structure"][name]["status"] == "underdetermined"
                and saved["records"][name]["domains"] == result["structure"][name]["domains"],
                "saved structure summary differs")
        structure[name] = {"passed": True, "status": checked["status"],
                           "trace_steps_checked": checked["trace_steps_checked"],
                           "triangle_certificates_checked": checked["triangle_saturation"]["certificates_checked"]}
    domains = {v: set(d) for v, d in zip(before["sides"], saved["records"]["before"]["domains"])}
    require(domains["p_u1"] == domains["u1"] == {1, 2, 3, 4}, "exceptional domains differ")
    require(all(domains[v] == {2, 3, 4} for v in core - {"u1"})
            and all(domains[v] == {1} for v in before["anchors"]), "actual domains differ")
    fixed = set(before["anchors"])
    residual = vertices - fixed
    uncommitted_component = component(adjacency, "p_u1", residual)
    boundary = set().union(*(adjacency[v] for v in uncommitted_component)) & fixed
    boundary_colors = {before["anchors"][v] for v in boundary}
    require(uncommitted_component == core | {"p_u1"} and len(boundary) == 15,
            "uncommitted component or boundary differs")
    criterion_a = {"sufficient_condition_met": False,
                   "component": sorted(uncommitted_component), "boundary": sorted(boundary),
                   "boundary_colors": sorted(boundary_colors), "candidate_domain": sorted(domains["p_u1"]),
                   "domain_boundary_intersection": sorted(domains["p_u1"] & boundary_colors)}
    require(domains["p_u1"] & boundary_colors == {1}, "criterion A obstruction differs")
    kempe_paths = {}
    for alternative in (2, 3, 4):
        allowed = {v for v in vertices if domains[v] & {1, alternative}}
        reached = component(adjacency, "p_u1", allowed)
        path = ["p_u1", "u1", "a1", "p_a1"]
        require(all(v in allowed for v in path)
                and all(b in adjacency[a] for a, b in zip(path, path[1:]))
                and path[-1] in fixed and reached == vertices, "Kempe obstruction path differs")
        kempe_paths[str(alternative)] = {"path_to_commitment": path,
                                         "candidate_component_size": len(reached),
                                         "reached_commitments": len(reached & fixed)}
    lists = {v: set(range(1, 5)) - {after["anchors"][w] for w in adjacency[v]
                                   if w in after["anchors"]} for v in core}
    degrees = {v: len(adjacency[v] & core) for v in core}
    require(all(lists[v] == {2, 3, 4} and degrees[v] >= len(lists[v]) for v in core),
            "list-peeling core differs")
    # The six edge-disjoint, internally vertex-disjoint paths form a K4 subdivision.
    subdivision = [["u1", "a1", "b1", "v1"], ["u2", "a2", "b2", "v2"],
                   ["u1", "u2"], ["u1", "v2"], ["v1", "u2"], ["v1", "v2"]]
    branches = {"u1", "v1", "u2", "v2"}
    require({frozenset((p[0], p[-1])) for p in subdivision}
            == {frozenset(pair) for pair in itertools.combinations(branches, 2)},
            "K4 branch endpoint pairs differ")
    interiors = [v for path in subdivision for v in path[1:-1]]
    require(len(interiors) == len(set(interiors)) and not set(interiors) & branches
            and all(frozenset((a, b)) in expected_core for p in subdivision for a, b in zip(p, p[1:])),
            "invalid K4 subdivision paths")
    checker_sources = {}
    for name, module in sorted(sys.modules.items()):
        if name.startswith(("scripts.", "fourcolor.")) and getattr(module, "__file__", None):
            path = Path(module.__file__).resolve()
            if path.suffix == ".py" and path.is_relative_to(ROOT):
                checker_sources[path.relative_to(ROOT).as_posix()] = sha(path)
    return {
        "version": "safe-commit-obstacle-independent-review-v1",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "passed": True, "files": {key: {"path": value, "sha256": sha(ROOT / value)} for key, value in files.items()},
        "reviewer_sha256": sha(__file__), "review_checker_sources": checker_sources,
        "original_frozen_sources_checked": len(plan["sources"]),
        "counts": {"vertices": len(vertices), "edges": len(edges), "core_vertices": len(core),
                   "core_edges": len(expected_core)},
        "structure_certificate_replay": structure,
        "exact_certificate_replay": review_exact(before, after, result["exact"], edges),
        "planar_drawing": review_drawing(construction, edges),
        "literal": ["p_u1", 1],
        "theorem_premise_checks": {
            "singleton": {"sufficient_condition_met": False, "domain": sorted(domains["p_u1"])},
            "A_boundary_color_orbit": criterion_a,
            "B_candidate_Kempe": {"sufficient_condition_met": False, "witness_paths": kempe_paths},
            "C_raw_list_peeling": {"sufficient_condition_met": False, "deletion_sequence": [],
                                   "remaining_core": sorted(core), "all_lists": [2, 3, 4],
                                   "degree_histogram": dict(sorted(Counter(degrees.values()).items()))},
            "D_residual_width_two": {"sufficient_condition_met": False,
                                     "K4_subdivision_paths": subdivision,
                                     "minimum_degree_of_H1": min(degrees.values()),
                                     "reason": "Residual graph contains the minimum-degree-3 subgraph H1 and an explicit K4 subdivision; no width-at-most-2 elimination exists."}},
        "hand_proof": [
            "In either H0, u=v=t in a three-coloring forces both triangle tips y=z=t, contradicting edge yz.",
            "The two H0 copies therefore force u1!=v1 and u2!=v2. Four literal cross edges make all four endpoints pairwise different, impossible with three colors.",
            "Fixing all sixteen private leaves to color 1 forces the entire H1 core into colors 2,3,4. The after state is therefore UNSAT.",
            "The before SAT witness has u1=1 and p_u1=2 and satisfies all fifteen existing private-leaf anchors."],
        "scope": {
            "producer_runs": 0, "exact_searches": 0,
            "review_is_new_experiment": False,
            "theorem_condition_failure_alone_proves_unsat": False,
            "unsat_basis": "independent saved-tree replay plus H0/H1 hand proof",
            "graph_interpretation": "Drawing vertices represent regions in an abstract planar adjacency graph; this is not the project's original mother-line geometry.",
            "leaf_edge_interpretation": "A bridge of the adjacency graph still encodes a separator between two different regions; it is not an original-map bridge.",
            "geometric_export_and_legal_mother_history": "not established by these artifacts",
            "reachability_from_standard_anchors": "not established by these artifacts; separate running experiment excluded",
            "conclusion": "Counterexample to arbitrary-precommitment nonconflicting-trial safety, not yet to every standard geometric run."}}


def main():
    """Save one exclusive new review or perform a no-write repeat check."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--output", type=Path,
                        default=ROOT / f"{PREFIX}-independent-review-{DATE}.json")
    args = parser.parse_args()
    reviewed = review()
    if not args.check_only:
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            json.dump(reviewed, stream, ensure_ascii=False, sort_keys=True, indent=2)
            stream.write("\n")
    print(json.dumps({"passed": reviewed["passed"], "all_sufficient_conditions_failed": True,
                      "unsat_nodes_replayed": reviewed["exact_certificate_replay"]["after_tree_nodes"],
                      "source_count": reviewed["original_frozen_sources_checked"],
                      "producer_runs": 0, "exact_searches": 0, "check_only": args.check_only}, sort_keys=True))


if __name__ == "__main__":
    main()
