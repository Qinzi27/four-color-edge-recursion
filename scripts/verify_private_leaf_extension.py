"""Exhaust the Havel private-leaf boundary by joining two exact relations.

The bit positions in a support set index full proper colorings of one core.
The much smaller 16-bit relation indexes ordered endpoint color pairs. No
producer, propagation code, or stored coloring participates in this check.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "outputs/safe-commit-obstacle-path-protocol-2026-10-18.json"
PROTOCOL = ROOT / "docs/PRIVATE_LEAF_PROTOCOL-2026-12-22.md"
INPUT_HASH = "313d24d05287774806d4af87cb3c286ad32e64675214a28dcf59bdd60c1542f8"
NAMES = "uvabycdz"
COLORS = (1, 2, 3, 4)
PAIRS = tuple(product(COLORS, repeat=2))


def require(condition, message):
    """Reject bad evidence even under optimized Python."""
    if not condition:
        raise ValueError(message)


def read_edges(raw):
    """Check the fixed decomposition against every separator of the raw graph."""
    vertices = {v + i for v in NAMES for i in "12"}
    expected = vertices | {"p_" + v for v in vertices}
    require(set(raw) == {"sides", "lines", "anchors"} and raw["anchors"] == {},
            "unexpected input restrictions")
    require(len(raw["sides"]) == 32 and set(raw["sides"]) == expected, "face identifiers")
    lines = raw["lines"]
    require(len(lines) == len({line["id"] for line in lines}) == 42, "line identities")
    require(all(line["kind"] == "separator" for line in lines), "unexpected bridge")
    actual = {frozenset((line["left"], line["right"])) for line in lines}
    internal = "ab ay by cd cz dz yz ua uc vb vd".split()
    required = {frozenset((a + i, b + i)) for a, b in internal for i in "12"}
    required.update(frozenset((v, "p_" + v)) for v in vertices)
    required.update(frozenset((a + "1", b + "2")) for a in "uv" for b in "uv")
    require(actual == required, "core, cross or leaf edges changed")
    return tuple((NAMES.index(a), NAMES.index(b)) for a, b in internal)


def direct_relation(words, leaves):
    """Reference check by literal inequalities without either bit encoding."""
    return {word[:2] for word in words if all(a != b for a, b in zip(word, leaves))}


def classify(edges, budget):
    """Index all proper core words and group leaf words by exact support."""
    proper = [word for word in product(COLORS, repeat=8)
              if all(word[a] != word[b] for a, b in edges)]
    # A set bit in equal[i][c] forbids this core word when leaf i is c.
    equal = [[0] * 5 for _ in NAMES]
    endpoints = {pair: 0 for pair in PAIRS}
    for j, word in enumerate(proper):
        bit = 1 << j
        endpoints[word[:2]] |= bit
        for i, c in enumerate(word):
            equal[i][c] |= bit
    counts, examples, direct_checks = Counter(), {}, 0
    full = (1 << len(proper)) - 1
    for number, leaves in enumerate(product(COLORS, repeat=8)):
        if number % 1024 == 0:
            budget()
        possible = full
        for i, color in enumerate(leaves):
            possible &= ~equal[i][color]
        mask = sum(1 << j for j, pair in enumerate(PAIRS) if possible & endpoints[pair])
        if any(leaves.count(c) >= 7 for c in COLORS):
            expanded = {pair for j, pair in enumerate(PAIRS) if mask & (1 << j)}
            require(expanded == direct_relation(proper, leaves), "endpoint support mismatch")
            direct_checks += 1
        # Prefer a nonconstant representative to expose counterexamples.
        if mask not in examples or len(set(leaves)) > 1:
            examples[mask] = leaves
        counts[mask] += 1
        if len(counts) > 4096:
            raise TimeoutError("class budget exceeded")
    require(sum(counts.values()) == 4**8 and direct_checks == 100, "incomplete word census")
    return len(proper), counts, examples, direct_checks


def join(counts, examples, budget):
    """Count all ordered pairs with multiplicity, including diagonal classes."""
    # All four cross edges are satisfied iff the two endpoint color sets
    # are disjoint. Repetition of a color within one pair is allowed.
    compatible = {}
    for left in counts:
        allowed = 0
        for j, pair in enumerate(PAIRS):
            if left & (1 << j):
                allowed |= sum(1 << k for k, other in enumerate(PAIRS)
                               if set(pair).isdisjoint(other))
        compatible[left] = allowed
    total = failed = 0
    bad = []
    for left, n in sorted(counts.items()):
        budget()
        for right, m in sorted(counts.items()):
            total += n * m
            if not (compatible[left] & right):
                failed += n * m
                word = examples[left] + examples[right]
                item = {"word": word, "weight": n * m, "masks": [left, right]}
                if len(bad) < 16:
                    bad.append(item)
                elif len(set(word)) > 1 and all(len(set(r["word"])) == 1 for r in bad):
                    bad[-1] = item
    budget()
    require(total == 4**16, "incomplete class join")
    passed = failed == 4 and {r["word"] for r in bad} == {(c,) * 16 for c in COLORS}
    return {"status": "passed" if passed else "disagreement",
            "ordered_class_pairs": len(counts)**2, "labelled_assignments": total,
            "extendible": total - failed, "nonextendible": failed,
            "incompatible_examples": bad}


def run():
    """Bind exact inputs before counting. A timeout never counts as UNSAT."""
    start = monotonic()

    def budget():
        """Check the predeclared soft time limit between batches."""
        if monotonic() - start > 180:
            raise TimeoutError("soft time limit reached")

    sources = {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest()
               for p in (INPUT, PROTOCOL, Path(__file__).resolve())}
    content = INPUT.read_bytes()
    require(sha256(content).hexdigest() == sources[INPUT.relative_to(ROOT).as_posix()]
            == INPUT_HASH, "input hash mismatch")
    edges = read_edges(json.loads(content)["raw"])
    report = {"sha256": sources, "seed": None, "palette": COLORS,
              "leaf_order": ["p_" + v + i for i in "12" for v in NAMES],
              "scope": "One static labelled boundary, no geometry or algorithmic reachability.",
              "oracle": "Independent full core words and exact ordered endpoint supports.",
              "solver_calls": 0, "soft_seconds": 180}
    try:
        proper, counts, samples, checked = classify(edges, budget)
        report.update(core_words=4**8, proper_core_words=proper, leaf_words=sum(counts.values()),
                      direct_checks=checked, distinct_relations=len(counts),
                      masks={str(k): n for k, n in sorted(counts.items())})
        report.update(join(counts, samples, budget))
    except TimeoutError as error:
        report.update(status="unknown", reason=str(error))
    return report


def main():
    """Write only to a new report, or print reproducible JSON on stdout."""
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
