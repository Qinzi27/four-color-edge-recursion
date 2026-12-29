#!/usr/bin/env python3
"""Rebuild the 14-to-12 transition certificates checked in Lean.

Python 3.10+, standard library only. The inputs comprise 2 <= q <= 5,
all 2**(q-1) initial interior phases and the integer right walls B strictly
between -q and q. The left wall is zero. No randomness or reflection
shortcuts are used. Ties use sorted tuples or a fixed traversal order.
A failure to construct any record terminates generation.

The search proposes witnesses. Lean checks both branches of every split
and the separate short_audit.py reads the final Lean literals.
"""
from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def horizontal_rows(q, t, row=(0,)):
    """Enumerate the four possible next heights at each step from the left."""
    if len(row) == q + 1:
        yield row
        return
    x = row[-1]
    parity = (x + t) % 2
    for y in range(x - 1 - parity, x + 3 - parity):
        yield from horizontal_rows(q, t, row + (y,))


def successors(phase, t, row, new=(0,)):
    """A moving group can rise, stay level or fall. Check the adjacent pair."""
    i = len(new)
    if i == len(row):
        yield new
        return
    x = new[-1]
    parity = (x + t + 1) % 2
    for move in ((-1, 0, 1) if phase[i] == t % 2 else (0,)):
        y = row[i] + move
        if x - 1 - parity <= y <= x + 2 - parity:
            yield from successors(phase, t, row, new + (y,))


def viable(phase, q):
    """Return the two parity graphs and all starts of six-step walks."""
    edges = [
        {x: tuple(successors(phase, t, x)) for x in horizontal_rows(q, t)}
        for t in (0, 1)
    ]
    allowed = set(edges[0])
    for t in reversed(range(6)):
        allowed = {x for x, ys in edges[t % 2].items() if any(y in allowed for y in ys)}
    return edges, sorted(allowed)


def minimum(rows):
    """Componentwise lower envelope of a nonempty family."""
    return tuple(map(min, zip(*rows)))


def maximum(rows):
    """Componentwise upper envelope of a nonempty family."""
    return tuple(map(max, zip(*rows)))


def routes(start, edges):
    """Retain the least and greatest paths to every reachable middle row."""
    paths = {start: ([start], [start])}
    for t in range(6):
        new = {}
        for x, (low, high) in paths.items():
            for y in edges[t % 2][x]:
                if y not in new:
                    new[y] = ([*low, y], [*high, y])
                else:
                    a, b = new[y]
                    new[y] = ([minimum(pair) for pair in zip(a, low)] + [y],
                              [maximum(pair) for pair in zip(b, high)] + [y])
        paths = new
    return paths


def trail(q, wall, phase, cut, small, t, i, z, up):
    """Propagate a violated endpoint bound to a wall or cut contradiction.

    Up means X[t,i] >= z. Its opposite means X[t,i] <= z. Directions
    0,1,2,3 mean left, right, earlier and later. Choose the first shortest
    derivation. The 48-bit storage allows 23 moves and a sentinel.
    """
    queue = deque([(t, i, z, ())])
    seen = set()
    while queue:
        t, i, z, steps = queue.popleft()
        if (t, i, z) in seen:
            continue
        seen.add((t, i, z))
        if i in (0, q):
            endpoint = 0 if i == 0 else wall
            if (endpoint < z if up else z < endpoint):
                return pack((*steps, 1), 2)
        if (t, i) == cut[:2] and up == small and (cut[2] < z if up else z <= cut[2]):
            return pack((*steps, 1), 2)
        if len(steps) == 23:
            continue
        for d in (0, 1, 2, 3):
            if d < 2:
                j = i + (-1 if d == 0 else 1)
                if not 0 <= j <= q:
                    continue
                s = t
                v = z + (-1 if up else 2) - ((z + t + 1 - d) % 2)
            else:
                s = t + (-1 if d == 2 else 1)
                if not 0 <= s <= 14:
                    continue
                j = i
                v = z + ((-1 if up else 1) if phase[i] == min(t, s) % 2 else 0)
            queue.append((s, j, v, (*steps, d)))
    raise ValueError(f"no short contradiction trail for q={q}, wall={wall}, cut={cut}")


def pack(values, width):
    """Join unsigned fields starting with the least significant bits."""
    result = 0
    for i, x in enumerate(values):
        if not 0 <= x < 1 << width:
            raise ValueError(f"{x} does not fit in a {width}-bit field")
        result |= x << (i * width)
    return result


def leaf(phase, q, wall, cut, small, bounds):
    """Encode two paths, variation witnesses and endpoint trails."""
    lower, upper = bounds
    if not all(x <= y for a, b in zip(lower, upper) for x, y in zip(a, b)):
        raise ValueError("inverted pair of paths")
    trails = []
    for t, t2 in ((0, 0), (14, 12)):
        for i in range(1, q):
            for up, z in ((False, lower[t2][i] - 1), (True, upper[t2][i] + 1)):
                trails.append(trail(q, wall, phase, cut, small, t, i, z, up))
    separation = []
    for i in range(1, q):
        t = min(range(13), key=lambda row: upper[row][i])
        s = max(range(13), key=lambda row: lower[row][i])
        if upper[t][i] >= lower[s][i]:
            raise ValueError(f"column {i} lacks separated times")
        separation.extend((t, s))

    def curve(panel):
        """Offset by 12 so entries are nonnegative and parity is unchanged."""
        return pack((x + 12 for row in panel for x in row), 5)

    return curve(lower), curve(upper), pack(separation, 4), pack(trails, 48)


def record(phase, q, wall, forward, reverse):
    """Find a common pair of bounds, splitting at most one endpoint coordinate."""
    edges, top = forward
    rev_edges, bottom = reverse
    top = [v for v in top if v[-1] == wall]
    bottom = [v for v in bottom if v[-1] == wall]
    if not top or not bottom:
        raise ValueError(f"empty endpoint domain at q={q}, wall={wall}")

    @lru_cache(None)
    def reach(x, backwards):
        """Memoise the six-step extremal paths for each endpoint row."""
        return routes(x, rev_edges if backwards else edges)

    def test(xs, ys):
        """Find bounds coinciding at time six and separated in each column."""
        a, b = reach(minimum(xs), False), reach(maximum(xs), False)
        c, d = reach(minimum(ys), True), reach(maximum(ys), True)
        common = sorted(a.keys() & b.keys() & c.keys() & d.keys())
        for start, end in ((0, 1), (1, 0), (0, 0), (1, 1)):
            for mid in common:
                lower = a[mid][start] + c[mid][end][-2::-1]
                upper = b[mid][start] + d[mid][end][-2::-1]
                if all(x < y for x, y in zip(minimum(upper)[1:-1], maximum(lower)[1:-1])):
                    return lower, upper
        return None

    together = test(top, bottom)
    if together is not None:
        cut = (0, 0, 0)
        return cut, leaf(phase, q, wall, cut, True, together), None

    # Try balanced split points first. Rational scores give an exact tie order.
    options = []
    for side, domain in enumerate((top, bottom)):
        for i in range(1, q):
            for z in range(min(x[i] for x in domain), max(x[i] for x in domain)):
                low = [x for x in domain if x[i] <= z]
                high = [x for x in domain if x[i] > z]
                balance = Fraction(min(len(low), len(high)), len(domain))
                options.append((balance, side, i, z, low, high))
    for _, side, i, z, low, high in sorted(options, reverse=True):
        left = test(top, low) if side else test(low, bottom)
        right = test(top, high) if side else test(high, bottom)
        if left is not None and right is not None:
            cut = (14 * side, i, z)
            return (cut, leaf(phase, q, wall, cut, True, left),
                    leaf(phase, q, wall, cut, False, right))
    raise ValueError(f"no one-cut certificate at q={q}, wall={wall}, phase={phase}")


def generate():
    """Exhaust the input space in width, phase, wall order."""
    records = []
    for q in range(2, 6):
        for mask in range(1 << (q - 1)):
            # A set bit makes a move possible at even time. The two walls
            # have fixed values. Reversing 14 steps exchanges the two phases.
            phase = (-1, *(0 if mask >> i & 1 else 1 for i in range(q - 1)), -1)
            reverse = (-1, *(1 - bit for bit in phase[1:-1]), -1)
            start, end = viable(phase, q), viable(reverse, q)
            for wall in range(1 - q, q):
                data = record(phase, q, wall, start, end)
                records.append((q, mask, wall, data))
    if len(records) != 226 or sum(1 + (r[2] is not None) for _, _, _, r in records) != 274:
        raise ValueError("unexpected number of records or leaves")
    return records


def render(records):
    """Write the indexed cases consumed by the kernel checker."""
    data = {(q, k, b): rec for q, k, b, rec in records}
    def leaf(d):
        return '⟨' + ','.join(str(x) for x in d) + '⟩' if d else 'default'
    def entry(rec):
        (t, i, z), u, v = rec
        return f'⟨{t},{i},{z},{leaf(u)},{leaf(v)}⟩'
    def group(q, k):
        lines = [entry(data[q, k, b]) for b in range(1-q, q)]
        return '[\n    ' + ',\n    '.join(lines) + ']'
    def width(q):
        return '[\n  ' + ',\n  '.join(group(q,k) for k in range(1 << (q-1))) + ']'
    return '''import Strip.ShortBounds

/-!
# The 226 short-word cases

Generated by witness/short_word.py. A value of default for the second
leaf is used only in a one-leaf case. All required indices and both
branches of every nontrivial split are checked by ShortBounds.all.
-/
namespace Strip.ShortTables

def book : ShortBounds.Book := [
''' + ',\n'.join(width(q) for q in range(2, 6)) + ''']

end Strip.ShortTables
'''


def main():
    """Compare in memory by default. An explicit output must not exist yet."""
    target = Path(__file__).resolve().parents[1] / "Strip" / "ShortTables.lean"
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="write to a new file")
    mode.add_argument("--check", action="store_true", help="check the committed table (default)")
    args = parser.parse_args()
    data = render(generate()).encode("utf-8")
    if args.output:
        with args.output.open("xb") as stream:
            stream.write(data)
    elif data != target.read_bytes():
        raise SystemExit("ShortTables.lean differs from the regenerated data")
    print(f"226 cases, 274 leaves, {len(data)} bytes")


if __name__ == "__main__":
    main()
