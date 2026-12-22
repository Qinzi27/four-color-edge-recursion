"""Direct DFS on a labelled 16-vertex graph with one distinguished edge.

The deleted, identity, and cyclic-shift edge runs start independently. No
color symmetry, partial-solution cache, or count from another run is used to
skip a branch. Only the edge inequalities and the designated uv matching
control the DFS.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

HERE = Path(__file__).resolve()
PLAN = HERE.with_suffix(".plan.json")
RESULT = HERE.with_suffix(".json")
LIMIT = 90
COLORS = (0, 1, 2, 3)


def graph():
    """Replace uw and vz twice, always taking the single-edge branch next."""
    vertices = list("uvwz")
    edges = {tuple(sorted(e)) for e in combinations(vertices, 2)}
    steps = []
    for i, (a, b) in enumerate([("u", "w"), ("u", "x1"),
                                 ("v", "z"), ("v", "x3")], start=1):
        x, y, z = [letter + str(i) for letter in "xyz"]
        vertices.extend([x, y, z])
        remove = tuple(sorted((a, b)))
        edges.remove(remove)
        additions = [(x, y), (x, z), (y, z), (a, x), (b, y), (b, z)]
        edges.update(tuple(sorted(e)) for e in additions)
        steps.append(dict(remove=remove, add=additions))
    if len(vertices) != len(set(vertices)) or len(vertices) != 16 or len(edges) != 26:
        raise ValueError("incorrect graph size")
    return dict(vertices=vertices, edges=sorted(edges), steps=steps)


def freeze():
    """Specify all three direct counts and the finite resource bound beforehand."""
    return dict(graph=graph(), workers=1, seed=None, soft_seconds=LIMIT,
                source_sha256=sha256(HERE.read_bytes()).hexdigest(),
                colors=COLORS, matching_on_all_other_edges="ordinary equality forbidden",
                forbidden_v_given_u={"deleted": None, "identity": [0, 1, 2, 3],
                                     "cyclic": [1, 2, 3, 0]},
                mode_order=["deleted", "identity", "cyclic"],
                scope="Full labelled colorings for the three specified instances only.",
                method="Plain DFS by vertex insertion order u,v,w,z,x1,y1,z1,... . "
                       "All ordered endpoint pairs retained without symmetry quotients.",
                incomplete="Deadline checked every 8192 nodes and after each run. "
                           "On timeout return unknown, never a completed comparison.")


def count(g, matching, deadline):
    """Count by assigning one vertex after another and checking earlier neighbors."""
    names = g["vertices"]
    order = {v: i for i, v in enumerate(names)}
    earlier = [[] for _ in names]
    for a, b in g["edges"]:
        i, j = sorted((order[a], order[b]))
        if (i, j) != (0, 1):
            earlier[j].append(i)
    labels = [-1]*len(names)
    counts = [[0]*4 for _ in COLORS]
    nodes = 0

    def visit(i):
        """Exactly one recursive visit per legal prefix of this cover."""
        nonlocal nodes
        nodes += 1
        if nodes % 8192 == 0 and monotonic() > deadline:
            raise TimeoutError()
        if i == len(labels):
            counts[labels[0]][labels[1]] += 1
            return
        excluded = {labels[j] for j in earlier[i]}
        if i == 1 and matching is not None:
            excluded.add(matching[labels[0]])
        for c in COLORS:
            if c not in excluded:
                labels[i] = c
                visit(i + 1)

    visit(0)
    if monotonic() > deadline:
        raise TimeoutError()
    return dict(matrix_u_by_v=counts, total=sum(map(sum, counts)), dfs_nodes=nodes)


def main():
    """Freeze the exact plan, or run with its original source and graph binding."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "run"))
    args = parser.parse_args()
    plan = freeze()
    expected = json.dumps(plan, sort_keys=True, indent=2) + "\n"
    if args.action == "plan":
        with PLAN.open("x", encoding="utf-8") as stream:
            stream.write(expected)
        return 0
    if PLAN.read_bytes() != expected.encode():
        raise ValueError("source or plan mismatch")
    record = dict(plan_sha256=sha256(PLAN.read_bytes()).hexdigest(),
                  source_sha256=plan["source_sha256"], runs={}, status="unknown")
    deadline = monotonic() + LIMIT
    try:
        for name in plan["mode_order"]:
            perm = plan["forbidden_v_given_u"][name]
            record["runs"][name] = count(plan["graph"], perm, deadline)
        # Check identities only after all independent enumeration has finished.
        runs = record["runs"]
        matrix = runs["deleted"]["matrix_u_by_v"]
        for name in ("identity", "cyclic"):
            perm = plan["forbidden_v_given_u"][name]
            computed = [[matrix[i][j] if perm[i] != j else 0 for j in COLORS] for i in COLORS]
            if computed != runs[name]["matrix_u_by_v"]:
                raise ValueError("independent DFS disagrees with endpoint restriction")
        record["identity_minus_cyclic"] = runs["identity"]["total"] - runs["cyclic"]["total"]
        record["status"] = "complete"
    except TimeoutError:
        record["reason"] = "soft budget exhausted"
    with RESULT.open("x", encoding="utf-8") as stream:
        json.dump(record, stream, indent=2)
        stream.write("\n")
    print(json.dumps(record))
    return 0 if record["status"] == "complete" else 1


if __name__ == "__main__":
    raise SystemExit(main())
