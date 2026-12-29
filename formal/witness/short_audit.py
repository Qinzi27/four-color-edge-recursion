#!/usr/bin/env python3
"""Audit the actual ShortTables.lean literals without importing the generator.

The complete domains are q=2..5, all initial interior phases, all integer
walls -q < B < q. Read the six tooth colours directly, enumerate every
legal lifted row at each parity, and calculate the relation of endpoints
at exactly 14 steps. Check both bound panels and every endpoint trail.
No random sampling or symmetry quotient is used. The checker also tries
five separate corruptions in memory and requires all five rejections.

This audits the finite local replacement only. It does not test the
extremum of a grid at any of the 38 heights.
"""
from __future__ import annotations

from collections import Counter
from copy import deepcopy
from functools import lru_cache
from hashlib import sha256
from itertools import accumulate, product
import json
from pathlib import Path
import re


class Invalid(ValueError):
    """An input certificate failed a named consistency check."""


def require(condition, label):
    """All checks remain active with python -O."""
    if not condition:
        raise Invalid(label)


def read_book(data):
    """Read only the literal list of records. Do not evaluate Lean or Python."""
    text = data.decode("utf-8")
    prefix = "def book : ShortBounds.Book := "
    require(text.count(prefix) == 1, "missing or repeated book")
    text = text.split(prefix)[1].strip()
    suffix = "end Strip.ShortTables"
    require(text.endswith(suffix), "unexpected end of module")
    raw = text[:-len(suffix)].replace("⟨", "[").replace("⟩", "]").replace("default", "null")
    require(re.fullmatch(r"[\s\[\],0-9nul-]+", raw), "non-literal entry")
    return json.loads(raw)


def fields(code, width, count):
    """Read via repeated division. Refuse unused high bits and negative codes."""
    require(type(code) is int and code >= 0, "invalid field")
    values = []
    for _ in range(count):
        code, remainder = divmod(code, 2 ** width)
        values.append(remainder)
    require(code == 0, "extra high bits")
    return values


@lru_cache(None)
def pair(x, parity):
    """Actual left and right pin colours at each lift, with odd rows reversed."""
    a, b = ((0, 1), (2, 1), (2, 0), (1, 0), (1, 2), (0, 2))[x % 6]
    return (b, a) if parity else (a, b)


def across(x, y, t):
    """Use the actual horizontal edge and the canonical lift distance."""
    return abs(x - y) <= 2 and pair(x, t % 2)[1] != pair(y, t % 2)[0]


def moves(mask, i, t):
    """Bit i-1 permits changes on even transitions, a zero bit on odd ones."""
    return (mask // (2 ** max(i - 1, 0)) + t) % 2 == 1


@lru_cache(None)
def candidates(q, parity):
    """Exhaust all 5**q step vectors, then filter on horizontal colour edges."""
    rows = []
    for jumps in product(range(-2, 3), repeat=q):
        row = tuple(accumulate(jumps, initial=0))
        if all(across(x, y, parity) for x, y in zip(row, row[1:])):
            rows.append(row)
    require(len(rows) == 4 ** q, "horizontal enumeration")
    return rows


@lru_cache(None)
def reachable(q, mask, wall):
    """Propagate bitsets of starting rows for fourteen complete transitions.

    Find edges by comparing pairs of whole rows. Both endpoints are even
    rows. This calculation uses no six-step hulls or extremal choices.
    """
    rows = [[r for r in candidates(q, parity) if r[-1] == wall] for parity in (0, 1)]
    edges = []
    for t in (0, 1):
        step = [int(moves(mask, i, t)) for i in range(1, q)]
        edges.append([
            [idx for idx, x in enumerate(rows[t])
             if all(abs(x[i] - y[i]) <= step[i - 1] for i in range(1, q))]
            for y in rows[1 - t]
        ])
    bits = [2 ** j for j in range(len(rows[0]))]
    for t in range(14):
        updated = []
        for predecessors in edges[t % 2]:
            union = 0
            for j in predecessors:
                union |= bits[j]
            updated.append(union)
        bits = updated
    return rows[0], bits


def verify_curve(q, mask, wall, code):
    """Read thirteen rows and check their two walls, colours and frozen moves."""
    size = q + 1
    tape = [x - 12 for x in fields(code, 5, 13 * size)]
    panel = [tape[t:t + size] for t in range(0, len(tape), size)]
    for t, row in enumerate(panel):
        require(row[0] == 0 and row[-1] == wall, "wrong wall")
        require(all(across(x, y, t) for x, y in zip(row, row[1:])), "bad horizontal")
        if t:
            for i in range(1, q):
                x, y = panel[t - 1][i], row[i]
                require(abs(x - y) <= int(moves(mask, i, t - 1)), "bad step")
                a, b = pair(x, (t - 1) % 2)
                c, d = pair(y, t % 2)
                require(a != c and b != d, "bad vertical")
    return panel


def check_trail(q, mask, wall, cut, small, t, i, up, z, path):
    """Propagate the forbidden half-line by enumerating local neighbour values.

    The attainable extreme is at the boundary or one unit farther in:
    shifting both ends by two preserves every horizontal test. This
    avoids using the generator's explicit horizontal floor formula.
    """
    require(path > 0, "absent trail")
    steps = 0
    while path != 1:
        require(path > 1 and steps < 23, "broken sentinel")
        path, d = divmod(path, 4)
        t2, i2 = ((t, i - 1), (t, i + 1), (t - 1, i), (t + 1, i))[d]
        require(0 <= t2 <= 14 and 0 <= i2 <= q, "trail leaves domain")
        if t == t2:
            values = (y for x in (z, z + (1 if up else -1))
                      for y in range(x - 2, x + 3)
                      if (across(x, y, t) if i < i2 else across(y, x, t)))
        else:
            radius = int(moves(mask, i, min(t, t2)))
            values = range(z - radius, z + radius + 1)
        z = min(values) if up else max(values)
        t, i = t2, i2
        steps += 1
    ct, ci, bound = cut
    contradiction = False
    if i == 0 or i == q:
        value = 0 if i == 0 else wall
        contradiction = value < z if up else z < value
    if (t, i) == (ct, ci) and up == small:
        contradiction |= (bound < z if up else z <= bound)
    require(contradiction, "trail ends without contradiction")
    return steps


def audit_leaf(q, mask, wall, cut, small, leaf, stats):
    """Verify a bounding pair and the complete endpoint relation for its branch."""
    require(type(leaf) is list and len(leaf) == 4, "missing leaf")
    lower, upper = (verify_curve(q, mask, wall, code) for code in leaf[:2])
    require(lower[6] == upper[6], "unmatched meeting row")
    require(all(x <= y for a, b in zip(lower, upper) for x, y in zip(a, b)), "unordered")
    times = iter(fields(leaf[2], 4, 2 * (q - 1)))
    for i in range(1, q):
        t, s = next(times), next(times)
        require(t <= 12 and s <= 12 and upper[t][i] < lower[s][i], "no separation")
    trails = iter(fields(leaf[3], 48, 4 * (q - 1)))
    for t, r in ((0, 0), (14, 12)):
        for i in range(1, q):
            for up, z in ((False, lower[r][i] - 1), (True, upper[r][i] + 1)):
                steps = check_trail(q, mask, wall, cut, small, t, i, up, z, next(trails))
                stats["trails"] += 1
                stats["longest"] = max(steps, stats["longest"])

    # Restrict the full fourteen-step relation to the selected branch,
    # separately testing both endpoint projections against the boxes.
    rows, relation = reachable(q, mask, wall)
    ct, ci, bound = cut
    selected = sum(2 ** j for j, x in enumerate(rows) if (x[ci] <= bound) == small)
    starts = 0
    pairs = 0

    def covered(x, t):
        """Test all endpoint coordinates, including both walls."""
        return all(lo <= v <= hi for lo, v, hi in zip(lower[t], x, upper[t]))

    for j, (bottom, sources) in enumerate(zip(rows, relation)):
        if ct == 0:
            sources &= selected
        elif not (selected & (2 ** j)):
            continue
        if sources:
            require(covered(bottom, 12), "uncovered final row")
            pairs += sources.bit_count()
            starts |= sources
    require(pairs > 0, "empty branch")
    for j, top in enumerate(rows):
        if starts & (2 ** j):
            require(covered(top, 0), "uncovered initial row")
    stats["endpoint_pairs"] += pairs
    stats["leaves"] += 1
    return pairs


def audit(book):
    """Check arities, indices, both branches, proof paths and endpoint coverage."""
    stats = Counter()
    require(len(book) == 4, "wrong width count")
    for q, masks in enumerate(book, 2):
        require(len(masks) == 2 ** (q - 1), "wrong mask count")
        for mask, cases in enumerate(masks):
            require(len(cases) == 2 * q - 1, "wrong case count")
            for wall, case in enumerate(cases, 1 - q):
                require(len(case) == 5, "wrong entry shape")
                cut = case[:3]
                require(all(type(x) is int for x in cut), "bad cut type")
                if cut == [0, 0, 0]:
                    require(case[4] is None, "unused leaf")
                else:
                    require(cut[0] in (0, 14) and 0 < cut[1] < q, "invalid split")
                    require(case[4] is not None, "missing second branch")
                    stats["splits"] += 1
                pairs = audit_leaf(q, mask, wall, cut, True, case[3], stats)
                if case[4] is not None:
                    pairs += audit_leaf(q, mask, wall, cut, False, case[4], stats)
                relation = reachable(q, mask, wall)[1]
                require(pairs == sum(x.bit_count() for x in relation), "incomplete relation")
                stats["records"] += 1
    require(stats["records"] == 226 and stats["leaves"] == 274, "bad total")
    return dict(stats)


def controls(book):
    """Corrupt isolated fields and require the specified failure each time."""
    failures = ("wrong case count", "wrong wall", "no separation",
                "absent trail", "missing second branch")
    for index, expected in enumerate(failures):
        sample = deepcopy(book)
        group = sample[0][0]
        leaf = group[0][3]
        if index == 0:
            group.pop()
        elif index == 1:
            leaf[0] ^= 1
        elif index == 2:
            leaf[2] = 0
        elif index == 3:
            leaf[3] &= ~((1 << 48) - 1)
        else:
            first = next(case for width in sample for mask in width
                         for case in mask if case[4] is not None)
            first[4] = None
        try:
            audit(sample)
        except Invalid as exc:
            require(str(exc) == expected, f"unexpected failure of control {index}")
        else:
            raise Invalid(f"accepted a corrupted sample in control {index}")
    return list(failures)


def main():
    """Emit the stable statistics and digest only after all checks pass."""
    data = (Path(__file__).resolve().parents[1] / "Strip" / "ShortTables.lean").read_bytes()
    book = read_book(data)
    report = audit(book)
    report["negative_controls"] = controls(book)
    report["sha256"] = sha256(data).hexdigest()
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
