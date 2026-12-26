"""Certify bounded-width separator coverage after conditioning the actual pins.

Only raw unequal-color edges are admitted. A fill edge records co-occurrence
in a table, never an extra inequality. Search is over structural orders,
independently of any coloring decision. This module has no oracle imports.
"""

from itertools import combinations, product


K = (1, 2, 3, 4)


def _require(ok, reason):
    """Use explicit errors even if Python assertions have been disabled."""
    if not ok:
        raise ValueError(reason)


def _bits(mask):
    """Yield raw input indices from a nonnegative integer bit set."""
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def _remove(graph, x):
    """Eliminate x, joining each remaining neighbor to all the others."""
    updated = list(graph)
    for y in _bits(graph[x]):
        updated[y] = (graph[y] | graph[x]) & ~((1 << y) | (1 << x))
    updated[x] = 0
    return tuple(updated)


def _search(initial, remaining, width, limit, info):
    """Search all permissible first vertices until a feasible order is found.

    Two surviving vertices are adjacent iff they are joined by a path
    whose internal vertices were eliminated. Thus the remaining mask alone
    determines the filled graph. The postorder failed-mask list certifies
    the failure DAG, with one outgoing arc per width-eligible choice.
    """
    failed = set()

    def visit(graph, alive):
        """Cache only exhausted subproblems. Never turn a cutoff into failure."""
        if not alive:
            return ()
        if alive in failed:
            return None
        if info["states"] >= limit:
            raise TimeoutError("order state budget")
        info["states"] += 1
        choices = sorted((graph[i].bit_count(), i) for i in _bits(alive)
                         if graph[i].bit_count() <= width)
        for _, x in choices:
            suffix = visit(_remove(graph, x), alive ^ (1 << x))
            if suffix is not None:
                return (x,) + suffix
        failed.add(alive)
        info["failed_masks"].append(alive)
        return None

    return visit(initial, remaining)


def _tables(sides, initial, order, allowed, pins, info):
    """Count by exact sum-product and reconstruct a witness in reverse order.

    A message row stores the count for each pivot color, in order 1..4.
    Absent rows have four zero counts. Neighbor assignments are enumerated
    on all four colors. A neighbor's unary constraint enters at its own
    pivot, avoiding either loss of a valid row or counting it twice.
    """
    graph = initial
    lookup = {x: j for j, x in enumerate(order)}
    buckets = {x: [] for x in order}
    factors, keys = {}, {}
    total = 1
    for x in order:
        boundary = tuple(_bits(graph[x]))
        keys[x] = boundary
        old = [j for j, y in enumerate(boundary) if (initial[x] >> y) & 1]
        positions = {v: i for i, v in enumerate((*boundary, x))}
        children = [(tuple(positions[v] for v in keys[y]), factors[y]) for y in buckets[x]]
        rows = {}
        for word in product(K, repeat=len(boundary)):
            counts = [0]*4
            for a in allowed[x]:
                if any(word[j] == a for j in old):
                    continue
                values = word + (a,)
                value = 1
                for indices, child in children:
                    row = child.get(tuple(values[j] for j in indices))
                    if row is None:
                        value = 0
                        break
                    value *= sum(row)
                counts[a-1] = value
            if any(counts):
                rows[word] = counts
        factors[x] = rows
        parent = min(boundary, key=lookup.__getitem__) if boundary else None
        if parent is None:
            total *= sum(rows.get((), ()))
        else:
            buckets[parent].append(x)
        info["tables"].append({
            "pivot": sides[x], "separator": [sides[i] for i in boundary],
            "parent": sides[parent] if parent is not None else None,
            "children": [sides[i] for i in buckets[x]],
            "true_neighbors": [sides[boundary[j]] for j in old],
            "fill_added": [[sides[u], sides[v]] for u, v in combinations(boundary, 2)
                           if not graph[u] & (1 << v)],
            "rows": [[list(w), counts] for w, counts in rows.items()]})
        graph = _remove(graph, x)
    info["count"] = total
    if total:
        witness = dict(pins)
        for x in reversed(order):
            row = factors[x][tuple(witness[sides[y]] for y in keys[x])]
            witness[sides[x]] = next(a for a in K if row[a-1])
        info["witness"] = witness
    info["status"] = "sat" if total else "unsat"


def analyze(sides, edges, pins, *, width=3, state_limit=50000):
    """Return exact coverage, solution count and separator tables when covered.

    Bind mask bits to the given side order, beginning at bit zero. Accept
    simple undirected edges, ignoring duplicate and reversed copies. A
    same-face bridge must be filtered by the caller, never sent as an
    inequality. 'uncovered' exhausts the width search. 'unknown' is a
    resource cutoff. Neither supplies a coloring or an infeasibility claim.
    """
    sides = list(sides)
    _require(all(type(x) is str for x in sides) and len(set(sides)) == len(sides),
             "expected distinct face identifiers")
    where = {x: i for i, x in enumerate(sides)}
    _require(isinstance(pins, dict) and all(x in where and type(c) is int and c in K
                                          for x, c in pins.items()), "bad pins")
    _require(type(width) is int and 0 <= width <= 6 and type(state_limit) is int
             and state_limit >= 0, "bad limits")
    raw = set()
    for a, b in edges:
        _require(a in where and b in where and a != b, "bad separator")
        raw.add(tuple(sorted((where[a], where[b]))))
    alive = sum(1 << i for i, x in enumerate(sides) if x not in pins)
    graph = [0]*len(sides)
    allowed = {i: set(K) for i in _bits(alive)}
    conflict = []
    for i, j in sorted(raw):
        a, b = sides[i], sides[j]
        if a in pins and b in pins:
            if pins[a] == pins[b]:
                conflict.append([a, b])
        elif a in pins:
            allowed[j].discard(pins[a])
        elif b in pins:
            allowed[i].discard(pins[b])
        else:
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    result = {"status": "unknown", "sides": sides, "pins": dict(pins),
              "raw_edges": [[sides[i], sides[j]] for i, j in sorted(raw)],
              "width_limit": width, "state_limit": state_limit, "states": 0,
              "residual_mask": alive, "failed_masks": [], "order": [], "width": None,
              "lists": {sides[i]: sorted(d) for i, d in allowed.items()},
              "tables": [], "count": None, "witness": None, "pin_conflicts": conflict}
    try:
        order = _search(tuple(graph), alive, width, state_limit, result)
        if order is None:
            result["status"] = "uncovered"
            return result
        result["order"] = [sides[i] for i in order]
        _tables(sides, tuple(graph), order, allowed, pins, result)
        result["width"] = max((len(row["separator"]) for row in result["tables"]), default=0)
        if conflict:
            # The residual tables omit the constant zero factor on two pins.
            result.update(status="unsat", count=0, witness=None)
        if result["status"] == "sat":
            w = result["witness"]
            _require(all(w[sides[i]] != w[sides[j]] for i, j in raw)
                     and all(w[x] == a for x, a in pins.items()), "invalid witness")
    except (TimeoutError, RecursionError, MemoryError) as exc:
        result.update(status="unknown", reason=type(exc).__name__, count=None, witness=None)
    return result
