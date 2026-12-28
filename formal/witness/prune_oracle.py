"""Exhaustive local checks for Strip.Prune. Run with python3 -B -O.

All inputs are generated here. Only the packed model uses the internal
codes of geometry18.cpp. No C++ source, binary or saved result is loaded.
"""
from functools import lru_cache
from itertools import product
import json

# Manuscript colours. X and U are different non-pin symbols.
X, U = -1, 0
COLORS = (1, 2, 3, 4)
PINS = (1, 2, 3)
FRAME = 2
PERMS = ((0, 1, 2, 3, 4), (0, 3, 2, 1, 4))
# N, NE, E, SE, S, SW, W, NW clockwise.
AXES = (0, 2, 4, 6)
INTERNAL = {1: 0, 2: 3, 3: 1, 4: 2, X: 7, U: 15}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def frame_check():
    count = rejected = 0
    for pin, left, right in product((1, 3, 4), repeat=3):
        if pin in (left, right):
            continue
        count += 1
        options = [x for x in COLORS if x not in (FRAME, pin, left, right)]
        require((not options) == (left != right), ('frame', pin, left, right))
        rejected += not options
    require((count, rejected) == (12, 6), ('frame totals', count, rejected))
    return dict(triples=count, rejected=rejected)


@lru_cache(maxsize=None)
def no_move(pin, left, right, other):
    """Try all 16 colourings of the released pin x and the centre y."""
    moves = 0
    for x, y in product(COLORS, repeat=2):
        if x not in (pin, left, right) and y != x and y not in other:
            moves += 1
    return moves == 0


def local_checks(ring):
    """Compare each direction separately, including partial neighbourhoods."""
    rejected = 0
    for i in AXES:
        pin = ring[i]
        if pin not in PINS:
            continue
        left, right = ring[i-1], ring[i+1]
        other = tuple(ring[j] for j in AXES if j != i)
        stuck = no_move(pin, left, right, other)
        rule = (left in PINS and right in PINS and left != right
                and set(other) == {1, 2, 3})
        require(stuck == rule, ('local', ring, i, stuck, rule))
        rejected += stuck
    return rejected


def rank(x, choices):
    """Zero means absent. Otherwise use the one-based position in choices."""
    return 0 if x >= 4 else 1 + choices.index(x)


def encode(ring, rename):
    """Reconstruct the five-bit U symbol using only the top and middle rows."""
    north, ne, east, _, _, _, west, nw = ring
    if max(west, east, north) >= 4:
        return 15
    if west == east:
        if north == west or min(nw, ne) >= 4:
            return 15
        # A present top diagonal avoids both the side colour and north.
        flags = 2 * (nw < 4) + 4 * (ne < 4)
        options = sorted({0, 1, 3} - {rename[west]})
        bit = options.index(rename[min(nw, ne)])
        return 6 + flags + bit
    third = 4 - west - east
    left = rank(nw, (east, third))
    right = rank(ne, (west, third))
    if north == third:
        return 16 + left + 3 * right
    if left and right and nw != ne:
        return 29
    if north == west and left:
        return 24 + left
    if north == east and right:
        return 26 + right
    return 15


def decode(tag, west, east, sw, south, se):
    """Receive only the tag, middle side pins and bottom row after renaming."""
    if tag == 15:
        return False
    if tag < 15:
        flags = tag - 6
        forced = sorted({0, 1, 3} - {west})[flags % 2]
        return south == forced and any(flags & side and diag < 4 and diag != forced
                                       for side, diag in ((2, sw), (4, se)))
    third = 4 - west - east
    if tag == 29:
        return south == third
    if tag >= 25:
        required = (third, east, third, west)[tag-25]
        return south == third and (sw if tag < 27 else se) == required
    right, left = divmod(tag - 16, 3)
    return ((max(south, sw, se) < 4 and sw != se)
            or (south == third and bool(left and right))
            or (south == west and left != 0 and sw == (third, east)[left-1])
            or (south == east and right != 0 and se == (third, west)[right-1]))


def ring_check():
    checked = legal = 0
    hist = [0] * 5
    tags = set()
    for ring in product((*PINS, X, U), repeat=8):
        checked += 1
        if any(x in PINS and x == ring[i-1] for i, x in enumerate(ring)):
            continue
        legal += 1
        original = local_checks(ring)
        internal = tuple(map(INTERNAL.__getitem__, ring))
        for flip, perm in enumerate(PERMS):
            mapped = tuple(perm[x] if x in PINS else x for x in ring)
            count = local_checks(mapped) if flip else original
            require(count == original, ('symmetry', ring, flip))
            rename = (flip, 1-flip, 2, 3)
            tag = encode(internal, rename)
            tags.add(tag)
            bottom = tuple(INTERNAL[mapped[i]] for i in (6, 2, 5, 4, 3))
            reject = decode(tag, *bottom)
            require(reject == (count > 0), ('packed', ring, flip, tag, count, reject))
            hist[count] += 1
    require(checked == 5**8 and legal == 153634, ('ring totals', checked, legal))
    require(hist == [305996, 1248, 24, 0, 0], ('directions', hist))
    # North equal to the third colour excludes that colour on both upper
    # diagonals. The two ternary ranks then take only the values 0 and 1.
    expected = {8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 25, 26, 27, 28, 29}
    require(tags == expected, ('tags', sorted(tags)))
    return dict(raw=checked, proper=legal, labelled=sum(hist), rejected=sum(hist[1:]),
                by_number_of_failed_directions=hist, tags=sorted(tags))


if __name__ == '__main__':
    print(json.dumps(dict(frame=frame_check(), hole=ring_check()), sort_keys=True))
