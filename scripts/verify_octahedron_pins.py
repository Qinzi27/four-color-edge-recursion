"""Exhaust all labelled pins on the double-frame octahedron with private leaves.

Ordinary path consistency sees a five-variable wheel after exact local leaf
elimination. A separate literal oracle projects full tripartite colorings.
No project solver or geometry code is imported.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
PROTOCOL = ROOT / "docs/OCTAHEDRON_PINS_PROTOCOL-2026-12-23.md"
SITES = "habcd"
K = (1, 2, 3, 4)
PINS = (0, *K)
PARTS = ("rh", "ac", "bd")
WHEEL = ("ha", "hb", "hc", "hd", "ab", "bc", "cd", "da")
SPEC = {"parts": PARTS, "leaf_edges": [(x, "p_" + x) for x in "r" + SITES],
        "anchors": {"r": 2, "p_r": 1}, "site_order": SITES, "pin_values": PINS,
        "unfixed": 0, "wheel_edges": WHEEL, "colors": K}
INDEX = range(5)
LIMIT = 180


def encode(value):
    """Produce reproducible JSON bytes for input and row fingerprints."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def require(ok, message):
    """Keep all evidence checks active under optimized Python."""
    if not ok:
        raise ValueError(message)


def local_classes(site):
    """Group explicit (core, leaf) pins by their exact residual core list."""
    groups = defaultdict(list)
    for c, leaf in product(PINS, repeat=2):
        choices = set(K) if site == "h" else set(K) - {2}
        if c:
            choices.intersection_update({c})
        choices.discard(leaf)
        groups[tuple(sorted(choices))].append((c, leaf))
    return dict(sorted(groups.items()))


def verify_local(site, groups):
    """Directly enumerate parent and leaf colors without the list reduction."""
    seen = set()
    for choices, members in groups.items():
        for core, leaf in members:
            raw = {(x, y) for x, y in product(K, repeat=2)
                   if x != y and (site == "h" or x != SPEC["anchors"]["r"])
                   and core in (0, x) and leaf in (0, y)}
            restored = {(x, y) for x in choices for y in ((leaf,) if leaf else K) if y != x}
            require(raw == restored and {x for x, _ in raw} == set(choices), "leaf projection")
            seen.add((core, leaf))
    require(seen == set(product(PINS, repeat=2)) and sum(map(len, groups.values())) == 25,
            "incomplete local partition")
    expected = (9, 21) if site == "h" else (7, 17)
    require((len(groups)-1, 25-len(groups[()])) == expected, "unexpected list counts")


@lru_cache(maxsize=8192)
def compose(left, right):
    """Compose two four-color relations, each stored in four 4-bit rows."""
    result = 0
    for shift in (0, 4, 8, 12):
        for via in (0, 1, 2, 3):
            if left & (1 << (shift + via)):
                result |= ((right >> (4*via)) & 15) << shift
    return result


def close(lists):
    """Ordinary PC only, with repeated indices to project unary restrictions."""
    matrix = []
    for i, x in enumerate(SITES):
        row = []
        for j, y in enumerate(SITES):
            adjacent = x+y in WHEEL or y+x in WHEEL
            row.append(sum(1 << (4*(a-1)+b-1) for a in lists[i] for b in lists[j]
                           if (i != j or a == b) and (not adjacent or a != b)))
        matrix.append(row)
    for scan in range(1, 402):
        changed = False
        for i, j, k in product(INDEX, repeat=3):
            before = matrix[i][j]
            after = before & compose(matrix[i][k], matrix[k][j])
            if not after:
                return None, scan
            if before != after:
                matrix[i][j] = after
                changed = True
        if not changed:
            return matrix, scan
    raise ValueError("PC exceeded its strict-deletion bound")


def literal_words():
    """Enumerate the original tripartite core without using wheel propagation."""
    adjacent = [(x, y) for left, right in combinations(PARTS, 2)
                for x in left for y in right]
    expected = {frozenset(e) for e in WHEEL} | {frozenset(("r", x)) for x in "abcd"}
    require(len(adjacent) == 12 and {frozenset(e) for e in adjacent} == expected,
            "edge descriptions disagree")
    words = []
    for word in product(K, repeat=5):
        values = {**SPEC["anchors"], **dict(zip(SITES, word))}
        if values["r"] != values["p_r"] and all(values[x] != values[y] for x, y in adjacent):
            words.append(word)
    return words


def compare(matrix, exact):
    """Require exact satisfiability, unary equality, and both pair directions."""
    require(bool(exact) == (matrix is not None), "PC conflict and oracle disagree")
    if matrix is None:
        return []
    extras = []
    for i in INDEX:
        unary = {a for a in K if matrix[i][i] & (1 << (5*(a-1)))}
        require(unary == {w[i] for w in exact}, "unary mismatch")
    for i, j in combinations(INDEX, 2):
        forward = {(a, b) for a, b in product(K, repeat=2)
                   if matrix[i][j] & (1 << (4*(a-1)+b-1))}
        reverse = {(b, a) for a, b in product(K, repeat=2)
                   if matrix[j][i] & (1 << (4*(a-1)+b-1))}
        true = {(w[i], w[j]) for w in exact}
        require(true <= forward == reverse, "lost pair or transpose mismatch")
        if forward - true:
            extras.append({"sites": SITES[i]+SITES[j], "unsupported": sorted(forward-true)})
    return extras


def run():
    """Complete all structural closures before the offline color census."""
    start = monotonic()
    stream = sha256()
    report = {"input": SPEC, "input_sha256": sha256(encode(SPEC)).hexdigest(),
              "sha256": {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest()
                         for p in (Path(__file__).resolve(), PROTOCOL)},
              "scope": "Static pins, ordinary PC on five core sites. No workflow reachability.",
              "soft_seconds": LIMIT, "seed": None, "production_calls": 0,
              "closures": 0, "compared": 0, "max_scans": 0}
    groups = {x: local_classes(x) for x in SITES}
    report["local_classes"] = {x: [{"list": k, "pin_pairs": v} for k, v in g.items()]
                               for x, g in groups.items()}
    counts, weights = Counter(), Counter()
    current = None

    def budget():
        """Stop on a soft deadline without relabeling unfinished cases."""
        if monotonic() - start > LIMIT:
            raise TimeoutError

    try:
        corpus = product(*(tuple(k for k in groups[x] if k) for x in SITES))
        closed = []
        for current in corpus:
            budget()
            matrix, scans = close(current)
            closed.append((current, matrix))
            report["closures"] += 1
            report["max_scans"] = max(report["max_scans"], scans)
        require(len(closed) == 9*7**4, "missing closure")
        for site, partition in groups.items():
            verify_local(site, partition)
        words = literal_words()
        report.update(core_words_checked=4**5, proper_core_words=len(words))
        for current, matrix in closed:
            budget()
            members = [groups[x][k] for x, k in zip(SITES, current)]
            weight = prod(map(len, members))
            exact = [w for w in words if all(a in choices for a, choices in zip(w, current))]
            extras = compare(matrix, exact)
            forced = {x: k[0] for x, k in zip(SITES, current) if len(k) == 1}
            clash = any(x in forced and forced[x] == forced.get(y) for x, y in WHEEL)
            require(not (clash and exact), "witness violates an adjacent pin")
            outcome = "direct_wheel_conflict" if clash else "sat" if exact else "proper_unsat"
            counts[outcome] += 1
            weights[outcome] += weight
            if extras:
                counts["sat_with_unsupported_pair"] += 1
                weights["sat_with_unsupported_pair"] += weight
                if "first_gap" not in report:
                    report["first_gap"] = {"lists": current, "pins": [v[0] for v in members],
                                           "gaps": extras, "solutions": exact, "pc": matrix}
            if current == ((1, 3, 4),)*5:
                report["hub_leaf_2_control"] = {"extra_pins": {"p_h": 2}, "lists": current,
                                                "gaps": extras, "solutions": exact, "pc": matrix}
            stream.update(encode([current, weight, matrix, exact]) + b"\n")
            report["compared"] += 1
        budget()
        valid = weights["direct_wheel_conflict"] + weights["sat"] + weights["proper_unsat"]
        require(valid == 21*17**4 and report["compared"] == 21609, "pin coverage")
        report.update(status="passed", list_classes=counts, pins_by_result=weights,
                      labelled_inputs=5**10, nonempty_local_lists=valid,
                      local_conflicts=5**10-valid, proper_pins=weights["sat"]+weights["proper_unsat"],
                      exact_unary_mismatches=0, lost_pairs=0, conflict_mismatches=0,
                      stream_sha256=stream.hexdigest())
    except (MemoryError, TimeoutError, ValueError) as exc:
        report.update(status="error" if isinstance(exc, ValueError) else "unknown",
                      reason=type(exc).__name__ + " " + str(exc), current_lists=current)
        if current is not None:
            report["representative"] = [groups[x][k][0] for x, k in zip(SITES, current)]
    return report


def main():
    """Print canonical evidence or create a fresh report exclusively."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output is not None and args.output.exists():
        parser.error("choose a fresh output name")
    report = run()
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output is None:
        print(payload, end="")
    else:
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(payload)
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
