"""Independent DFS census of all tree-normalized full 3-covers of the Moser graph.

Vertex labels and local colors are zero-based. On an edge (i,j), i < j, a
permutation p forbids p[c_i] as the color at j. No changes to the graph or
color permutations are performed after the spanning tree normalization.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
from time import monotonic


INPUT = {
    "vertices": list(range(7)),
    "edges": [[0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [0, 4],
              [1, 5], [1, 6], [4, 5], [4, 6], [5, 6]],
    "colors": [0, 1, 2],
    "matchings": "All full matchings, oriented from smaller to larger vertex.",
    "normalization": "Lexicographic Kruskal spanning tree identity, no further quotient.",
    "workers": 1,
    "soft_seconds": 60,
    "seed": None,
    "scope": "R only, Moser graph, q=3. No P or Q tests or partial covers.",
}


def split_edges(edges):
    """Merge components explicitly to choose the first spanning tree."""
    group = INPUT["vertices"][:]
    tree, chords = [], []
    for x, y in sorted(edges):
        i, j = group[x], group[y]
        if i != j:
            tree.append((x, y))
            group = [i if value == j else value for value in group]
        else:
            chords.append((x, y))
    if len(tree) != 6 or len(chords) != 5 or len(set(group)) != 1:
        raise ValueError("wrong spanning tree or dimension")
    return tree, chords


def count_solutions(forbidden):
    """Count without calculating any endpoint matrix or prefiltering covers."""
    visited = [[] for _ in INPUT["vertices"]]
    for (x, y), p in forbidden.items():
        visited[y].append((x, p))
    labels = [-1] * len(visited)

    def dfs(i):
        """Visit each color at vertex i compatible with all earlier vertices."""
        if i == len(labels):
            return 1
        total = 0
        for c in INPUT["colors"]:
            if all(p[labels[x]] != c for x, p in visited[i]):
                labels[i] = c
                total += dfs(i + 1)
        return total

    return dfs(0)


def main():
    """Bind the fixed input and code, then save an exclusive census receipt."""
    start = monotonic()
    source_digest = sha256(Path(__file__).read_bytes()).hexdigest()
    canonical = json.dumps(INPUT, sort_keys=True, separators=(",", ":")).encode()
    input_digest = sha256(canonical).hexdigest()
    tree, chords = split_edges(INPUT["edges"])
    perms = tuple(permutations(INPUT["colors"]))
    forbidden = {edge: perms[0] for edge in tree}
    histogram, bad = Counter(), []
    for assignment in product(perms, repeat=5):
        if monotonic() - start >= INPUT["soft_seconds"]:
            break
        forbidden.update(zip(chords, assignment))
        number = count_solutions(forbidden)
        histogram[number] += 1
        if number == 0:
            bad.append(assignment)

    complete = sum(histogram.values()) == 6**5
    report = {
        "input": INPUT, "input_sha256": input_digest, "source_sha256": source_digest,
        "tree": tree, "chords": chords, "examined": sum(histogram.values()),
        "status": "complete" if complete else "unknown",
        "histogram": dict(sorted(histogram.items())),
        "bad_cover_chord_permutations": bad,
        "only_bad_is_identity": bad == [(perms[0],) * 5] if complete else None,
    }
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out', type=Path)
    path = cli.parse_args().out
    if path is not None:
        with path.open("x", encoding="utf-8") as handle:
            json.dump(report, handle, indent=2)
            handle.write("\n")
    else:
        print(json.dumps(report, indent=2))
    return 0 if complete and report["only_bad_is_identity"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
