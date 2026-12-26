"""Independent finite checks of the framed-grid gap manuscript, standard library only.

Run from the repository root with Python 3.10+ and no -O.
The optional --out file is created exclusively. Without it the report goes to stdout.
"""
from __future__ import annotations
import argparse
from collections import Counter, deque
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "docs/GRID_GAP_PROTOCOL-2026-12-24.md"
T, U, WALL = 0, 5, 2
P = (1, 3)
ALL = (1, 2, 3, 4)
SENTINEL = (WALL,) * 7
DEADLINE = float("inf")


def budget():
    """A timeout is never evidence of infeasibility."""
    if monotonic() > DEADLINE:
        raise TimeoutError("incomplete run")


def compatible(a, b):
    """Two adjacent grid sites, ignoring all restrictions on U except separation."""
    if T in (a, b):
        return U not in (a, b)
    return U in (a, b) or a != b


def tiles():
    """Bottom, middle, top site and four middle incidences in W,E,S,N order.

    The top row is deliberately relaxed. Its tree sites only need distinct
    incident labels on the contacts actually inspected. The middle row is interior.
    """
    for low, mid, high in product((T, *P), (T, *P, U), (T, *P, U)):
        if not (compatible(low, mid) and compatible(mid, high)):
            continue
        if low == T and mid != T:
            continue  # isolated horizontal seed site must have two vertical edges
        if mid != T:
            yield (low, mid, high, None, None, None, None)
            continue
        for w, e, s, n in permutations(ALL):
            if (s != low if low != T else s not in (2, 4)):
                continue
            if high != T and n != high:
                continue
            yield (low, mid, high, w, e, s, n)


def pair(a, b, squares):
    """Check all horizontal restrictions visible across two consecutive columns."""
    if a == SENTINEL or b == SENTINEL:
        tile, index = (b, 3) if a == SENTINEL else (a, 4)
        return tile[0] in P and (tile[1] != T or tile[index] == WALL)
    if a[0] == b[0] == T or any(not compatible(a[i], b[i]) for i in range(3)):
        return False
    if squares and a[1] == b[1] == a[2] == b[2] == T:
        return False
    if a[1] == b[1] == T:
        return a[4] == b[3]
    if a[1] == T:
        return a[4] == b[1]
    if b[1] == T:
        return b[3] == a[1]
    return True


def triple(a, b, c):
    """Finish the seed and top constraints at the middle of three columns."""
    if b[0] == T and a[0] == c[0]:
        return False
    if b[2] == T:
        # Do not impose frame conditions for a top boundary that may be a corner.
        incoming = [v[2] for v in (a, c) if v[2] in P]
        if b[1] == T:
            incoming.append(b[6])
        elif b[1] in P:
            incoming.append(b[1])
        if len(set(incoming)) != len(incoming):
            return False
    return True


def automaton(squares=True):
    """Close all reachable suffix states. A word is not restricted to a fixed length."""
    alphabet = tuple(tiles())
    successor = {a: [b for b in alphabet if pair(a, b, squares)]
                 for a in (SENTINEL, *alphabet)}
    parent = {}
    queue = deque()
    for b in successor[SENTINEL]:
        state = (SENTINEL, b, False, b[1] == T)
        parent[state] = None
        queue.append(state)
    transitions = terminals = offending = 0
    witness = None
    while queue:
        budget()
        a, b, has_seed, adds = state = queue.popleft()
        if has_seed and pair(b, SENTINEL, squares) and triple(a, b, SENTINEL):
            terminals += 1
            if adds:
                offending += 1
                if witness is None:
                    witness, z = [], state
                    while z:
                        witness.append(z[1])
                        z = parent[z]
                    witness.reverse()
        for c in successor[b]:
            if not triple(a, b, c):
                continue
            transitions += 1
            z = (b, c, has_seed or c[0] == T, adds or (c[0] != T and c[1] == T))
            if z not in parent:
                parent[z] = state
                queue.append(z)
                if len(parent) > 500000:
                    raise RuntimeError("state limit reached")
    return dict(tiles=len(alphabet), states=len(parent), transitions=transitions,
                terminal_states=terminals, bad_terminal_states=offending, witness=witness)


def graph(m, n):
    """Actual row-major cell graph and four-color domains, frame excluded once."""
    neighbors, masks = [], []
    for i in range(m*n):
        y, x = divmod(i, n)
        near = [v*n+u for v, u in ((y-1,x), (y,x-1), (y,x+1), (y+1,x))
                if 0 <= u < n and 0 <= v < m]
        neighbors.append(near)
        masks.append(15 if len(near) == 4 else 13)
    return neighbors, masks


def comb(m, k, word):
    """Bit j selects the bottom for the gap between teeth j and j+1."""
    n = 3*k
    pins = {}
    for x in range(n):
        if x % 3 == 1:
            continue
        j = (x-2)//3
        for y in range(m):
            if 0 <= j < k-1 and y == ((word >> j) & 1)*(m-1):
                continue
            pins[y*n+x] = 1 if (y + (x % 3 == 2)) % 2 == 0 else 3
    return pins


def count(neighbors, masks, pins, release=None):
    """Count actual solutions. No labels, tree shape or pin-location rule is used."""
    initial = masks.copy()
    for v, color in pins.items():
        if v != release:
            initial[v] &= 1 << (color-1)
    nodes = 0

    def dfs(domains, todo):
        nonlocal nodes
        nodes += 1
        if nodes > 100000:
            raise RuntimeError("query node limit reached")
        while todo:
            v = todo.pop()
            bit = domains[v]
            if not bit:
                return 0
            for w in neighbors[v]:
                old = domains[w]
                if not old & bit:
                    continue
                new = old & ~bit
                if new == 0:
                    return 0
                domains[w] = new
                if new & (new-1) == 0:
                    todo.append(w)
        for v, mask in enumerate(domains):
            if mask & (mask-1):
                total = 0
                while mask:
                    branch = domains.copy()
                    branch[v] = mask & -mask
                    mask &= mask-1
                    total += dfs(branch, [v])
                return total
        return 1

    return dfs(initial, [v for v, x in enumerate(initial) if x.bit_count() <= 1]), nodes


def cds(m, k):
    """Check a connected dominating witness directly, without assuming optimality."""
    n = 3*k
    S = {n+x for x in range(1, n-1)} | {1, n-2}
    S |= {y*n+x for y in range(1, m) for x in range(1, n, 3)}
    adj, _ = graph(m, n)
    seen, todo = set(), [min(S)]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(w for w in adj[v] if w in S)
    assert seen == S and len(S) == k*(m+1)
    assert all(v in S or S.intersection(adj[v]) for v in range(m*n))
    return len(S)


def tiny(m, n):
    """Exhaust all full solutions and proper two-pin-color placements on small grids.

    Each bit of a support integer represents one distinct full grid coloring.
    Stop descending only when an existing subset is already impossible, counting
    the remaining proper extensions separately by a cache of the latest row.
    """
    from functools import lru_cache
    size = m*n
    solution = [0]*size
    supports = [{1:0, 3:0} for _ in range(size)]
    solutions = 0

    def all_full(i):
        nonlocal solutions
        if i == size:
            bit = 1 << solutions
            for j, c in enumerate(solution):
                if c in P:
                    supports[j][c] |= bit
            solutions += 1
            return
        y, x = divmod(i, n)
        for c in ALL:
            if c == 2 and (y in (0, m-1) or x in (0, n-1)):
                continue
            if (x and solution[i-1] == c) or (y and solution[i-n] == c):
                continue
            solution[i] = c
            all_full(i+1)
    all_full(0)
    universe = (1 << solutions)-1
    histogram = Counter()
    proper = feasible = 0

    @lru_cache(None)
    def suffix(i, recent):
        if i == size:
            return 1
        return sum(suffix(i+1, recent[1:]+(c,)) for c in (0, *P)
                   if not c or (recent[0] != c and (i % n == 0 or recent[-1] != c)))

    def visit(i, recent, mask, selected):
        nonlocal proper, feasible
        if not mask:
            proper += suffix(i, recent)
            # For each specified position require at least one witness after deletion.
            for a in range(len(selected)):
                common = universe
                for b, support in enumerate(selected):
                    if a != b:
                        common &= support
                if not common:
                    return
            histogram[len(selected)] += 1
            return
        if i == size:
            feasible += 1
            proper += 1
            return
        visit(i+1, recent[1:]+(0,), mask, selected)
        for c in P:
            if recent[0] == c or (i % n and recent[-1] == c):
                continue
            f = supports[i][c]
            visit(i+1, recent[1:]+(c,), mask & f, selected+(f,))
    visit(0, (0,)*n, universe, ())
    assert proper == suffix(0, (0,)*n)
    return dict(m=m, n=n, full=solutions, proper=proper, feasible=feasible,
                minimal_by_size=dict(sorted(histogram.items())), maximum=max(histogram, default=0))


def arithmetic():
    """Check integer consequences for either orientation, independently of existence."""
    pairs = 0
    for m, n in product(range(7, 101), repeat=2):
        w = min(m, n)
        cap = (2*m*n-2*w+6)//3
        no_line = (2*m*n-m-n+5)//3
        assert no_line < cap or (2*m*n-2*w+6) % 3 != 0
        assert no_line <= cap
        for h, width in ((m,n), (n,m)):
            if width % 3 == 0 and h % 2 == 0:
                k = width//3
                p = 2*k*(h-1)+2
                assert p <= cap
                if h >= width-3:
                    assert no_line <= p
                    if h >= width:
                        assert no_line < p and p == cap
                    if h % 3 == 0 and width % 2 == 0:
                        assert 2*(h//3)*(width-1)+2 <= p
        if n % 3 == 0 and m > n and m % 2:
            k = n//3
            assert 2*m*k-k-no_line >= (m-5+2)//3
        pairs += 1
    return pairs


def run():
    """Frozen exhaustive bridge sweep, with deterministic IDs and result digests."""
    global DEADLINE
    DEADLINE = monotonic()+600
    assert __debug__
    positive, relaxed = automaton(), automaton(False)
    assert positive["terminal_states"] and not positive["bad_terminal_states"], positive
    small = [tiny(j,j) for j in (3,4)]
    # These small controls need not attain a multiple-of-three strip formula.
    assert all(item["maximum"] <= (2*item["n"]**2-2*item["n"]+6)//3 for item in small)
    result = dict(protocol=sha256(PLAN.read_bytes()).hexdigest(),
                  source=sha256(Path(__file__).read_bytes()).hexdigest(),
                  python=sys.version.split()[0], row=positive, drop_square=relaxed,
                  small=small, arithmetic=arithmetic(), cds=[], cases=[])
    hist = Counter()
    for k in range(3,7):
        n = 3*k
        for m in range(n-3, 2*n+2):
            result["cds"].append([m, n, cds(m, k)])
        heights = [m for m in range(n-3, n+6) if m%2 == 0]+[2*n]
        for m in heights:
            adj, base = graph(m,n)
            for word in range(1 << (k-1)):
                budget()
                pins = comb(m,k,word)
                key = m, n, word
                assert len(pins) == 2*k*(m-1)+2, key
                raw, nodes = count(adj,base,pins)
                assert not raw, (key, raw)
                outcomes = []
                for v in sorted(pins):
                    score, cost = count(adj, base, pins, v)
                    nodes += cost
                    outcomes.append(score)
                actual = Counter(outcomes)
                assert actual == {1:2*m+2*k-2, 2:2*(k-1)*(m-3), 7:2*(k-1)}, (key,actual)
                hist.update(actual)
                result["cases"].append(dict(m=m,n=n,word=word,pins=len(pins),full=raw,
                    histogram=dict(actual),nodes=nodes,counts_sha256=sha256(bytes(outcomes)).hexdigest()))
    budget()
    result["totals"] = dict(layouts=len(result["cases"]), deletions=sum(hist.values()),
                            solutions_per_deletion=dict(hist), cds=len(result["cds"]))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O")
    data = run()
    if args.out:
        with args.out.open("x", encoding="utf-8") as file:
            json.dump(data, file, ensure_ascii=False, indent=2)
            file.write("\n")
        print(json.dumps({k:v for k,v in data.items() if k not in ("cases","cds")}, indent=2))
    else:
        print(json.dumps(data, indent=2))
