"""Offline raw-edge oracle for the archived Havel graph with private leaves.

The only decomposition used here is the literal two-copy construction in
the October archive. No decision, message, fill edge or candidate domain
is read from the algorithm under test. This module has no solver imports.
"""

from itertools import product

COLORS = (1, 2, 3, 4)
BASE = ("u", "v", "a", "b", "y", "c", "d", "z")
HALVES = tuple(tuple(x+i for x in BASE) for i in ("1", "2"))
MASKS = tuple(tuple(a for a in COLORS if m & (1 << (a-1))) for m in range(16))
# Entry (a,b) has bit (a-1)*4 + (b-1), oriented in raw side order.
RECT = tuple(tuple(sum(1 << (4*(a-1)+b-1) for a in left for b in right)
                   for right in MASKS) for left in MASKS)
DIAG = tuple(sum(1 << (5*(a-1)) for a in vals) for vals in MASKS)


def _need(ok, why):
    """Keep the raw validation active even under python -O."""
    if not ok:
        raise ValueError(why)


def _leaf(x):
    """Private-leaf naming convention in the archived drawing-free graph."""
    return "p_"+x


def _read(raw, extra):
    """Read shores, check the exact Havel incidence, and validate hard pins."""
    _need({"lines", "sides"} <= set(raw) <=
          {"lines", "sides", "anchors", "states", "point_contacts"} and not raw.get("states"),
          "expected raw Havel contacts")
    core = set(HALVES[0]+HALVES[1])
    names = core | {_leaf(x) for x in core}
    sides = raw["sides"]
    _need(len(sides) == len(names) and set(sides) == names, "unexpected Havel identities")
    edges, ids = set(), set()
    for row in raw["lines"]:
        x, y = row["left"], row["right"]
        _need(x in names and y in names and row["id"] not in ids, "unknown face or reused line")
        ids.add(row["id"])
        _need(row["kind"] == ("bridge" if x == y else "separator"), "invalid line kind")
        if x != y:
            edges.add(frozenset((x, y)))
    expected = {frozenset((x, _leaf(x))) for x in core}
    expected.update(frozenset((x, y)) for x in HALVES[0][:2] for y in HALVES[1][:2])
    for suffix in ("1", "2"):
        for pair in ("ab", "ay", "by", "cd", "cz", "dz", "yz", "ua", "uc", "vb", "vd"):
            expected.add(frozenset(x+suffix for x in pair))
    _need(edges == expected, "not the two Havel copies with 16 private leaves")
    anchors = raw.get("anchors", {})
    _need(isinstance(anchors, dict) and isinstance(extra, dict), "hard pins must be dictionaries")
    for source in (anchors, extra):
        _need(all(x in names and type(a) is int and a in COLORS for x, a in source.items()),
              "bad pin")
    _need(all(extra[x] == anchors[x] for x in anchors.keys() & extra.keys()), "anchor changed")
    return sides, edges, {**anchors, **extra}


def _local(core, edges, pins):
    """Enumerate one copy with its leaves and pool by the two terminal colors.

    For a fixed eight-site word each private leaf independently avoids
    its own parent. Their option counts multiply. At different sites
    every product of options is legal given this word. At one and the
    same site only diagonal pairs can occur.
    """
    order = core + tuple(map(_leaf, core))
    size = len(order)
    inside = [tuple(core.index(v) for v in e) for e in edges if e <= set(core)]
    choices = [(pins[x],) if x in pins else COLORS for x in core]
    leaf_domains = [1 << (pins[x]-1) if x in pins else 15 for x in order[8:]]
    groups = {}
    for word in product(*choices):
        if any(word[i] == word[j] for i, j in inside):
            continue
        marks = [1 << (a-1) for a in word]
        leaves = [dom & ~bit for dom, bit in zip(leaf_domains, marks)]
        if 0 in leaves:
            continue
        marks.extend(leaves)
        weight = 1
        for m in leaves:
            weight *= len(MASKS[m])
        key = word[:2]
        if key not in groups:
            groups[key] = {"mass": 0, "counts": [[0]*4 for _ in order],
                           "support": [0]*size, "pairs": [[0]*size for _ in order]}
        g = groups[key]
        g["mass"] += weight
        for i, m in enumerate(marks):
            # Holding one site's color fixes precisely one independent choice.
            each = weight // len(MASKS[m])
            for a in MASKS[m]:
                g["counts"][i][a-1] += each
            g["support"][i] |= m
            row = g["pairs"][i]
            products = RECT[m]
            for j, n in enumerate(marks):
                row[j] |= products[n] if i != j else DIAG[m]
    return order, groups


def truth(raw, extra):
    """Return exact counts and projections in the given raw face order.

    count is the number of labelled completions. counts[i][a-1] is the
    exact completion count with raw side i fixed to color a. domains[i]
    is its sorted positive support, and relations[i][j] is the oriented
    16-bit support mask. Infeasibility yields all-zero counts and masks.
    """
    sides, edges, pins = _read(raw, extra)
    halves = [_local(core, edges, pins) for core in HALVES]
    positions = [[sides.index(x) for x in order] for order, _ in halves]
    counts = [[0]*4 for _ in sides]
    pairs = [[0]*len(sides) for _ in sides]
    total = 0
    for (s, left), (t, right) in product(halves[0][1].items(), halves[1][1].items()):
        # Exactly the four cross edges require the two palettes to be disjoint.
        if set(s) & set(t):
            continue
        total += left["mass"] * right["mass"]
        for pos, local, other in ((positions[0], left, right), (positions[1], right, left)):
            for i, x in enumerate(pos):
                for k, val in enumerate(local["counts"][i]):
                    counts[x][k] += val * other["mass"]
                for j, y in enumerate(pos):
                    pairs[x][y] |= local["pairs"][i][j]
        # The product is exact across halves only within this terminal pair.
        for i, x in enumerate(positions[0]):
            a = left["support"][i]
            for j, y in enumerate(positions[1]):
                b = right["support"][j]
                pairs[x][y] |= RECT[a][b]
                pairs[y][x] |= RECT[b][a]
    _need(all(sum(row) == total for row in counts), "inconsistent marginals")
    domains = [[a for a in COLORS if row[a-1]] for row in counts]
    return {"count": total, "domains": domains, "relations": pairs, "counts": counts}
