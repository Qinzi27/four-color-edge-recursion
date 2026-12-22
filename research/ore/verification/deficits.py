"""Independent Q* check using bit sets of all proper assignments.

This is an exact finite test on the fixed graphs below. The seed and strategy
are fixed. No solver, previous run, or project coloring module is consulted.
Use 'plan' before 'run'. The latter prints a provenance-bound JSON receipt.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import factorial
from pathlib import Path
from time import monotonic

HERE = Path(__file__).resolve()
PLAN = HERE.with_suffix(".plan.json")
GRAPHS = (
    ("K4", 3, 4, tuple(combinations(range(4), 2))),
    ("M", 3, 7, ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4),
                 (1, 5), (1, 6), (4, 5), (4, 6), (5, 6))),
    ("K5", 4, 5, tuple(combinations(range(5), 2))),
)
LIMIT = 180


def split(edges):
    """Return lexicographic Kruskal tree and all nontree edges."""
    groups = {v: v for edge in edges for v in edge}
    tree, chords = [], []
    for e in sorted(edges):
        x, y = (groups[v] for v in e)
        if x == y:
            chords.append(e)
        else:
            tree.append(e)
            groups = {v: x if g == y else g for v, g in groups.items()}
    if len(set(groups.values())) != 1:
        raise ValueError("disconnected graph after deletion")
    return tree, chords


def make_plan():
    """Declare the labelled population, palettes and comparison rule in full."""
    jobs = []
    for name, q, n, edges in GRAPHS:
        h, remainder = divmod(n-1, q)
        if remainder:
            raise ValueError("wrong Ore order")
        for v in range(n):
            rest = sorted(e for e in edges if v not in e)
            adjacent = sorted(x for e in edges if v in e for x in e if x != v)
            tree, chords = split(rest)
            covers = factorial(q)**len(chords)
            vectors = q**len(adjacent)
            jobs.append(dict(name=name, q=q, h=h, T=factorial(q-1)**h,
                             vertices=list(range(n)), edges=list(edges), remove=v,
                             neighbors=adjacent, tree=tree, chords=chords,
                             covers=covers, vectors_per_cover=vectors,
                             ordered_rows_per_cover=len(adjacent)*(len(adjacent)-1)*q))
    return dict(scope="Q* only for K4, M, K5 with full cover matchings. No claim of general proof.",
                seed=None, workers=1, soft_seconds=LIMIT, jobs=jobs,
                source_sha256=sha256(HERE.read_bytes()).hexdigest(),
                gauge="Lexicographic Kruskal tree identity, no simultaneous color quotient.",
                assignments="Colors 0..q-1. Each oriented edge x<y forbids (a,p[a]).",
                vectors="One arbitrary forbidden color per ordered neighbor of the deleted vertex.",
                test="For each ordered pair i!=j and fixed d_i, sum over d_j the maximum of "
                     "max(T-N,0) over all remaining forbidden coordinates. Require sum <= T.",
                method="Bitsets of all assignments on remaining vertices. Exact intersection/popcount.",
                unknown="A soft timeout checked between covers is incomplete, never a pass.")


def check_time(deadline):
    """An expired budget stops the census even if all completed jobs passed."""
    if monotonic() > deadline:
        raise TimeoutError()


def evaluate(job, deadline):
    """Count extensions for every cover and vector and test every ordered row."""
    q, v, target = job["q"], job["remove"], job["T"]
    vertices = [w for w in job["vertices"] if w != v]
    adjacent = job["neighbors"]
    colors = range(q)
    pairs = list(combinations(range(len(adjacent)), 2))
    symbols = tuple(permutations(colors))

    # Bit k identifies the k-th word on the remaining vertices, whether or
    # not this word is compatible with the normalized tree or any chord.
    equal = {w: [0]*q for w in vertices}
    total = q**len(vertices)
    all_words = (1 << total)-1
    for k, word in enumerate(product(colors, repeat=len(vertices))):
        for w, c in zip(vertices, word):
            equal[w][c] |= 1 << k

    def match_mask(edge, p):
        """Keep the words avoiding the matching p on this single edge."""
        x, y = edge
        keep = all_words
        for c in colors:
            keep &= ~(equal[x][c] & equal[y][p[c]])
        return keep

    tree_bits = all_words
    for edge in job["tree"]:
        tree_bits &= match_mask(edge, symbols[0])
    chord_masks = [[match_mask(edge, p) for p in symbols] for edge in job["chords"]]
    vectors = []
    for d in product(colors, repeat=len(adjacent)):
        mask = all_words
        for w, c in zip(adjacent, d):
            mask &= ~equal[w][c]
        vectors.append((mask, tuple(d[i]*q + d[j] for i, j in pairs)))
    if len(vectors) != job["vectors_per_cover"]:
        raise ValueError("incomplete forbidden vectors")

    count = 0
    row_hist = Counter()
    bad = None
    for pi in product(range(len(symbols)), repeat=len(chord_masks)):
        check_time(deadline)
        proper = tree_bits
        for chord, index in zip(chord_masks, pi):
            proper &= chord[index]
        # One q-by-q matrix per unordered pair, traversed in both directions.
        maxima = [[0]*(q*q) for _ in pairs]
        for allowed, cells in vectors:
            shortfall = target - (proper & allowed).bit_count()
            if shortfall > 0:
                for matrix, cell in zip(maxima, cells):
                    if shortfall > matrix[cell]:
                        matrix[cell] = shortfall
        count += 1
        for (i, j), matrix in zip(pairs, maxima):
            for a in colors:
                horizontal = sum(matrix[a*q:(a+1)*q])
                vertical = sum(matrix[a::q])
                row_hist[horizontal] += 1
                row_hist[vertical] += 1
                if max(horizontal, vertical) > target and bad is None:
                    bad = dict(permutations=[symbols[idx] for idx in pi],
                               pair=[adjacent[i], adjacent[j]], fixed=a,
                               horizontal=horizontal, vertical=vertical, matrix=matrix)
    if count != job["covers"] or sum(row_hist.values()) != count*job["ordered_rows_per_cover"]:
        raise ValueError("incomplete coverage")
    return dict(name=job["name"], remove=v, T=target, covers=count,
                vectors=count*len(vectors), ordered_rows=sum(row_hist.values()),
                row_sum_histogram=dict(sorted(row_hist.items())),
                maximum_shortfall_sum=max(row_hist), first_violation=bad)


def main():
    """Freeze or verify the plan and return machine-readable evidence."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "run"))
    args = parser.parse_args()
    expected = json.dumps(make_plan(), indent=2, sort_keys=True) + "\n"
    if args.action == "plan":
        with PLAN.open("x", encoding="utf-8") as handle:
            handle.write(expected)
        return 0
    data = PLAN.read_bytes()
    if data != expected.encode():
        raise ValueError("source or input changed after declaration")
    plan = json.loads(data)
    deadline = monotonic() + LIMIT
    result = dict(source_sha256=plan["source_sha256"], plan_sha256=sha256(data).hexdigest(),
                  jobs=[], status="unknown")
    try:
        for job in plan["jobs"]:
            result["jobs"].append(evaluate(job, deadline))
        check_time(deadline)
        result["status"] = ("passed" if all(row["first_violation"] is None
                                           for row in result["jobs"]) else "disagreement")
    except TimeoutError:
        result["reason"] = "soft time budget exhausted"
    for key in ("covers", "vectors", "ordered_rows"):
        result[key] = sum(row[key] for row in result["jobs"])
    print(json.dumps(result, indent=2))
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
