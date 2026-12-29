"""Audit width-18 palette CNFs by reconstructing their labelled incidences.

The only geometric inputs are row masks and the visible width. No colour
variables, sites, adjacency lists or solver data from the encoder are reused.
Scan possible *targets* of contacts, gathering all tree sites that see each
target. Give each semantic object a rank equal to its earliest contact. This
recovers DIMACS numbering without allocating variables during a tree walk.

The comparison ignores clause order but preserves the sign, position and
multiplicity of every literal in each tuple, and multiplicities of clauses.
This is an audit of the finite encoding. It does not prove the geometric
hypotheses or replace the separate refutation checker.
"""

from collections import Counter


# A padded row has frame slots 0 and 19 around the 18 physical columns.
# Physical cell (i,j) has address 20*(i+1)+j+1, including the last input row.
_STRIDE = 20
_STEPS = (-_STRIDE, _STRIDE, -1, 1)
_PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
_FRAME = ("frame",)


def _geometry(rows, width):
    """Group incidences by target, then recover the encounter-order labels."""
    marks = set()
    for row, mask in enumerate(rows, 1):
        if type(mask) is not int or not 0 <= mask < 1 << width:
            raise ValueError(("invalid tree mask", row))
        while mask:
            low = mask & -mask
            marks.add(_STRIDE * row + low.bit_length())
            mask -= low

    # Only marks strictly above the last row emit a four-way constraint.
    spokes = {s: [None] * 4 for s in marks if s < _STRIDE * len(rows)}
    rank = {_FRAME: -1}
    for target in range(_STRIDE * (len(rows) + 1)):
        for direction, step in enumerate(_STEPS):
            source = target - step
            if source not in spokes:
                continue
            line, slot = divmod(target, _STRIDE)
            if line == 0 or slot in (0, 19):
                key = _FRAME
            elif slot > width:
                # An unrestricted fresh colour at an artificial right cut.
                key = ("open", source)
            elif target in marks:
                # Reversing an internal edge leaves this key invariant.
                key = ("edge", min(target, source), max(target, source))
            else:
                key = ("pin", target)
            spokes[source][direction] = key
            encounter = 4 * source + direction
            rank[key] = min(encounter, rank.get(key, encounter))

    if any(None in star for star in spokes.values()) or len(set(rank.values())) != len(rank):
        raise ValueError("missing direction or ambiguous contact rank")
    order = sorted(rank, key=rank.get)
    pins = [key[1] for key in order if key[0] == "pin"]
    # The second group of variables gives a separate alternate colour for
    # each pin, in order of its first appearance, not in coordinate order.
    order.extend(("release", p) for p in pins)
    return order, spokes, pins


def _expected(order, spokes, pins, missing):
    """Derive colour domains and all inequalities as a clause multiset."""
    labels = {key: tuple(range(4*i+1, 4*i+5)) for i, key in enumerate(order)}
    expected = Counter()
    for key, block in labels.items():
        barred = set()
        if key == _FRAME:
            barred.update((1, 2, 3))
        elif key[0] in ("pin", "release"):
            line, slot = divmod(key[1], _STRIDE)
            if line == 1 or slot in (1, 18):
                barred.add(0)
            if key[0] == "pin":
                barred.add(missing)
        expected[tuple(v for i, v in enumerate(block) if i not in barred)] += 1
        for i in barred:
            expected[(-block[i],)] += 1
        for i, j in _PAIRS:
            expected[-block[i], -block[j]] += 1

    def exclude(first, second):
        """Two semantic objects must not have the same colour."""
        for a, b in zip(labels[first], labels[second]):
            expected[-a, -b] += 1

    # Each tree point sees four distinct colours, even if a frame or
    # pin variable also occurs elsewhere.
    for star in spokes.values():
        for i, j in _PAIRS:
            exclude(star[i], star[j])

    visible = set(pins)
    for p in pins:
        exclude(("release", p), ("pin", p))
        # Enumerate each undirected pin edge once, to the right or below.
        # Its two release tests are directional. The two release variables
        # have no mutual constraint because only one pin is released at once.
        for q in (p + 1, p + _STRIDE):
            if q in visible:
                exclude(("pin", p), ("pin", q))
                exclude(("release", p), ("pin", q))
                exclude(("release", q), ("pin", p))
    return expected


def audit(rows, width, missing, n, clauses):
    """Return counts on exact agreement, or raise ValueError on any mismatch.

    Width 10 is a partial view with an open right cut. Width 18 includes
    both physical sides. The two missing-colour representatives distinguish
    absence of the frame colour from absence of a different colour.
    """
    rows = tuple(rows)
    if type(width) is not int or width not in (10, 18) or not rows:
        raise ValueError("expected a nonempty 10- or 18-column view")
    if type(missing) is not int or missing not in (0, 3):
        raise ValueError("invalid missing colour representative")
    order, spokes, pins = _geometry(rows, width)
    if type(n) is not int or n != 4 * len(order):
        raise ValueError(("Boolean variable count mismatch", n, 4 * len(order)))

    remaining = _expected(order, spokes, pins, missing)
    count = 0
    for clause in clauses:
        count += 1
        if type(clause) is not tuple or not 1 <= len(clause) <= 4:
            raise ValueError(("invalid clause shape", count))
        if any(type(v) is not int or not 1 <= abs(v) <= n for v in clause):
            raise ValueError(("invalid literal", count))
        if not remaining[clause]:
            raise ValueError(("unexpected or over-repeated clause", count, clause))
        remaining[clause] -= 1
    for clause, multiplicity in remaining.items():
        if multiplicity:
            raise ValueError(("missing clause", clause, multiplicity))
    return {"stars": len(spokes), "pins": len(pins), "variables": n, "clauses": count}


def controls(rows, width, missing, n, clauses):
    """Accept a reordering, then reject damaged copies of a real formula."""
    rows, original = tuple(rows), list(clauses)
    audit(rows, width, missing, n, reversed(original))
    if len(original) < 2 or original[0] != (1,):
        raise ValueError("control requires a nontrivial formula")
    altered = [
        (n + 4, original),
        (n, original[:-1]),
        (n, original + [original[0]]),
        (n, [original[1]] + original[1:]),
        (n, [(-1,)] + original[1:]),
        (n, [(True,)] + original[1:]),
        (n, [(0,)] + original[1:]),
        (n, [(n + 1,)] + original[1:]),
        (n, [()] + original[1:]),
    ]
    for index, (size, damaged) in enumerate(altered):
        try:
            audit(rows, width, missing, size, damaged)
        except ValueError:
            continue
        raise ValueError(("accepted corrupted formula", index))
    return {"accepted": 1, "rejected": len(altered)}
