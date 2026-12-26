"""Certify the width or a common-face obstruction on every Havel core subset.

All paths and elimination orders are checked against literal induced edges.
No production code, coloring oracle, geometry or scheduling heuristics enter.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "outputs/safe-commit-obstacle-path-protocol-2026-10-18.json"
PROTOCOL = ROOT / "docs/PRIVATE_LEAF_WIDTH_PROTOCOL-2026-12-23.md"
INPUT_HASH = "313d24d05287774806d4af87cb3c286ad32e64675214a28dcf59bdd60c1542f8"
NAMES = tuple(v + i for i in "12" for v in "uvabycdz")
LIMIT = 180


def require(condition, message):
    """Check obligations even when Python assertions have been disabled."""
    if not condition:
        raise ValueError(message)


def read_core(content):
    """Match every raw separator before extracting the 26 core edges."""
    raw = json.loads(content)["raw"]
    require(set(raw) == {"anchors", "sides", "lines"} and raw["anchors"] == {},
            "unexpected restrictions")
    labels = set(NAMES) | {"p_" + v for v in NAMES}
    require(len(raw["sides"]) == 32 and set(raw["sides"]) == labels, "face labels")
    lines = raw["lines"]
    require(len(lines) == len({r["id"] for r in lines}) == 42, "separator identities")
    require(all(r["kind"] == "separator" for r in lines), "unexpected line kind")
    edges = {frozenset((r["left"], r["right"])) for r in lines}
    internal = "ab ay by cd cz dz yz ua uc vb vd".split()
    expected = {frozenset((a + i, b + i)) for i in "12" for a, b in internal}
    expected.update(frozenset((a + "1", b + "2")) for a in "uv" for b in "uv")
    leaves = {frozenset((v, "p_" + v)) for v in NAMES}
    require(edges == expected | leaves, "raw graph changed")
    return {tuple(sorted((NAMES.index(a), NAMES.index(b)))) for a, b in edges - leaves}


def neighbors(vertices, edges):
    """Build fresh adjacency sets so fill never changes the source edges."""
    adj = {v: set() for v in sorted(vertices)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def eliminate(vertices, edges):
    """Try the first available degree-zero, one or two vertex at each step."""
    adj = neighbors(vertices, edges)
    order = []
    while adj:
        vertex = next((v for v in adj if len(adj[v]) <= 2), None)
        if vertex is None:
            return None
        order.append(vertex)
        adjacent = adj.pop(vertex)
        for v in adjacent:
            adj[v].remove(vertex)
            adj[v].update(adjacent - {v})
    return order


def replay_order(vertices, edges, order):
    """Reconstruct fill by scanning the live edge list, independently of adj."""
    require(len(order) == len(vertices) and set(order) == vertices, "order coverage")
    live = set(edges)
    for vertex in order:
        incident = {e for e in live if vertex in e}
        require(len(incident) <= 2, "width exceeds two")
        live.difference_update(incident)
        if len(incident) == 2:
            endpoints = set().union(*incident) - {vertex}
            live.add(tuple(sorted(endpoints)))
    require(not live, "unprocessed edges")


def find_paths(vertices, edges):
    """Shrink a stalled graph, then follow its candidate subdivision paths."""
    retained = set(edges)
    for edge in sorted(edges):
        if eliminate(vertices, retained - {edge}) is None:
            retained.remove(edge)
    adj = neighbors(vertices, retained)
    branches = {v for v in vertices if len(adj[v]) == 3}
    if len(branches) != 4 or any(len(row) not in (0, 2, 3) for row in adj.values()):
        raise LookupError("no four-branch template")
    paths = []
    for start in sorted(branches):
        for nxt in sorted(adj[start]):
            path = [start, nxt]
            while path[-1] not in branches:
                following, = adj[path[-1]] - {path[-2]}
                if following in path[1:]:
                    raise LookupError("no terminal branch")
                path.append(following)
            if start < path[-1]:
                paths.append(path)
    return paths


def verify_paths(vertices, edges, paths):
    """Check a literal K4 subdivision and a missing B vertex for each face."""
    joins = {(p[0], p[-1]): p for p in paths}
    branches = sorted({v for pair in joins for v in pair})
    require(len(branches) == 4 and len(paths) == 6
            and set(joins) == set(combinations(branches, 2)), "branch pairs")
    used = set(branches)
    for path in paths:
        require(len(path) == len(set(path)) and set(path) <= vertices, "simple path")
        require(used.isdisjoint(path[1:-1]), "non-disjoint interiors")
        require(all(tuple(sorted(e)) in edges for e in zip(path, path[1:])), "missing edge")
        used.update(path[1:-1])
    exposed = {v for v in used if NAMES[v][0] not in "uv"}
    misses = {}
    for triple in combinations(branches, 3):
        cycle = set().union(*(joins[pair] for pair in combinations(triple, 2)))
        if not exposed - cycle:
            raise LookupError("uncertified facial cycle")
        misses[",".join(NAMES[v] for v in triple)] = NAMES[min(exposed - cycle)]
    return {"mask": sum(1 << v for v in used), "missing_B_by_triangle": misses,
            "paths": [[NAMES[v] for v in path] for path in paths], "uses": 0}


def run():
    """Bind evidence before testing, retaining the first incomplete obligation."""
    start = monotonic()
    digest = sha256()
    counts = [{"order": 0, "subdivision": 0} for _ in range(17)]
    templates = []
    report = {"seed": None, "soft_seconds": LIMIT, "bit_order": NAMES,
              "scope": "All labelled induced core subsets. No geometry or coloring runs.",
              "solver_calls": 0, "counts_by_vertex_count": counts, "templates": templates,
              "completed": 0, "order": 0, "subdivision": 0, "sha256": {}}
    mask = None
    try:
        content = INPUT.read_bytes()
        for path in (Path(__file__).resolve(), PROTOCOL, INPUT):
            data = content if path == INPUT else path.read_bytes()
            report["sha256"][path.relative_to(ROOT).as_posix()] = sha256(data).hexdigest()
        require(sha256(content).hexdigest() == INPUT_HASH, "raw input hash mismatch")
        core = read_core(content)
        for mask in range(1 << len(NAMES)):
            if monotonic() - start > LIMIT:
                raise TimeoutError("soft limit reached")
            vertices = {v for v in range(len(NAMES)) if mask & (1 << v)}
            edges = {e for e in core if e[0] in vertices and e[1] in vertices}
            order = eliminate(vertices, edges)
            if order is not None:
                replay_order(vertices, edges, order)
                kind, evidence = "order", order
                if len(order) > len(report.get("largest_order", [])):
                    report["largest_order"] = [NAMES[v] for v in order]
            else:
                # All masks use the same labelled induced core. Any contained
                # verified subdivision survives, regardless of extra edges.
                item = next((t for t in templates if t["mask"] & mask == t["mask"]), None)
                if item is None:
                    item = verify_paths(vertices, edges, find_paths(vertices, edges))
                    require(item["mask"] == mask, "earlier subset missed")
                    templates.append(item)
                item["uses"] += 1
                kind, evidence = "subdivision", item["mask"]
            row = json.dumps([mask, kind, evidence], separators=(",", ":"))
            digest.update((row + "\n").encode("ascii"))
            counts[len(vertices)][kind] += 1
            report[kind] += 1
            report["completed"] += 1
        require(report["order"] + report["subdivision"] == 65536, "subset count")
        require(sum(t["uses"] for t in templates) == report["subdivision"], "template count")
        report["status"] = "passed"
    except (TimeoutError, MemoryError, LookupError, ValueError, OSError) as error:
        incomplete = isinstance(error, (TimeoutError, MemoryError)) or type(error) is LookupError
        # Operating system diagnostics may include a private absolute path.
        detail = "file access" if isinstance(error, OSError) and not incomplete else str(error)
        report.update(status="unknown" if incomplete else "error", mask=mask,
                      reason=type(error).__name__ + " " + detail)
    report["outcome_stream_sha256"] = digest.hexdigest()
    return report


def main():
    """Print JSON or create an exclusive report without replacing earlier work."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run()
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(payload)
    else:
        print(payload, end="")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
