"""Replay a bounded-width elimination certificate independently of its producer.

The verifier rebuilds each filled graph from the connected components
of *removed* vertices. It recomputes each table by eliminating explicit
unary and true-edge factors, without using the producer's child buckets.
The public entry point returns True only for conclusive records.
"""

from itertools import combinations, product


COLORS = (1, 2, 3, 4)


def _require(ok, reason):
    """Never silently disable a check when running in optimized mode."""
    if not ok:
        raise ValueError(reason)


def _same(got, expected, reason):
    """Require literal JSON equality, distinguishing booleans from integers."""
    _require(type(got) is type(expected), reason)
    if type(expected) is dict:
        _require(set(got) == set(expected), reason)
        for field, value in expected.items():
            _same(got[field], value, reason)
    elif type(expected) is list:
        _require(len(got) == len(expected), reason)
        for item, value in zip(got, expected):
            _same(item, value, reason)
    else:
        _require(got == expected, reason)


def _graph_at(initial, kept):
    """Join boundary vertices of each deleted component, never adding a true edge."""
    graph = {x: initial[x] & kept for x in kept}
    unseen = set(initial) - kept
    while unseen:
        todo = [unseen.pop()]
        boundary = set()
        while todo:
            x = todo.pop()
            boundary.update(initial[x] & kept)
            for y in initial[x] & unseen:
                unseen.remove(y)
                todo.append(y)
        for x in boundary:
            graph[x].update(boundary - {x})
    return graph


def _check_search(record, initial, rank, bit, start, covered):
    """Inspect the failed-mask proof DAG, order and deterministic DFS accounting.

    Children of a failed node must all be earlier failures. Along the success
    path exactly the lower-priority-index choices before the saved pivot have
    already failed. This verifies the proof without running another search.
    """
    failed = record["failed_masks"]
    order = record["order"]
    width = record["width_limit"]
    _require(type(failed) is list and type(order) is list, "bad search certificate")
    _require(type(record["states"]) is int and record["states"] == len(failed) + len(order)
             and record["states"] <= record["state_limit"], "state accounting")
    _require(all(type(m) is int and m > 0 and m & start == m for m in failed)
             and len(set(failed)) == len(failed), "bad failed masks")
    _require(all(type(x) is str and x in rank for x in order), "bad order labels")
    if covered:
        _require(len(order) == len(initial) and set(order) == set(initial), "order coverage")
    else:
        _require(not order and failed and failed[-1] == start, "missing failed root")

    def choices(kept):
        """Return eligible pivots in the declared degree and raw-index order."""
        adj = _graph_at(initial, kept)
        return sorted((x for x in kept if len(adj[x]) <= width),
                      key=lambda x: (len(adj[x]), rank[x]))

    seen = set()
    successors = {}
    for mask in failed:
        kept = {x for x in initial if bit[x] & mask}
        children = [mask - bit[x] for x in choices(kept)]
        _require(all(child in seen for child in children), "unproved eligible child")
        successors[mask] = children
        seen.add(mask)
    roots = []
    if covered:
        mask, kept = start, set(initial)
        for x in order:
            _require(mask not in seen, "success mask also declared failed")
            options = choices(kept)
            _require(x in options, "ineligible elimination")
            roots.extend(mask - bit[y] for y in options[:options.index(x)])
            mask -= bit[x]
            kept.remove(x)
    else:
        roots.append(start)
    # Reconstruct the postorder of the memoized failure forest iteratively.
    todo = [(m, False) for m in reversed(roots)]
    done, post = set(), []
    while todo:
        mask, finish = todo.pop()
        if mask in done:
            continue
        _require(mask in successors, "missing earlier branch")
        if finish:
            post.append(mask)
            done.add(mask)
        else:
            todo.append((mask, True))
            todo.extend((m, False) for m in reversed(successors[mask]))
    _same(failed, post, "extraneous or reordered failed masks")


def _replay_factors(initial, rank, lists, order, saved):
    """Eliminate literal factors and verify every separator count and fill label."""
    _require(type(saved) is list and len(saved) == len(order), "table count")
    factors = [((x,), {(a,): 1 for a in allowed}) for x, allowed in lists.items()]
    neq = {(a, b): 1 for a in COLORS for b in COLORS if a != b}
    factors.extend(((x, y), neq) for x in initial for y in initial[x] if rank[x] < rank[y])
    kept = set(initial)
    priorities = {x: i for i, x in enumerate(order)}
    children = {x: [] for x in order}
    peak = 0
    for x, received in zip(order, saved):
        graph = _graph_at(initial, kept)
        sep = sorted(graph[x], key=rank.get)
        peak = max(peak, len(sep))
        own = [(scope, table) for scope, table in factors if x in scope]
        factors = [(scope, table) for scope, table in factors if x not in scope]
        _require({v for scope, _ in own for v in scope} == {x, *sep}, "factor scope")
        # A zero factor still has a structural scope. Fill labels do not
        # contribute new inequalities. Counts remain arbitrary-size integers.
        totals, rows = {}, []
        for key in product(COLORS, repeat=len(sep)):
            assignment = dict(zip(sep, key))
            counts = []
            for a in COLORS:
                assignment[x] = a
                count = 1
                for scope, table in own:
                    count *= table.get(tuple(assignment[y] for y in scope), 0)
                    if count == 0:
                        break
                counts.append(count)
            if sum(counts):
                totals[key] = sum(counts)
                rows.append([list(key), counts])
        factors.append((tuple(sep), totals))
        parent = min(sep, key=priorities.get) if sep else None
        if parent is not None:
            children[parent].append(x)
        expected = {"pivot": x, "separator": sep, "parent": parent, "children": children[x],
                    "true_neighbors": [v for v in sep if v in initial[x]],
                    "fill_added": [[u, v] for u, v in combinations(sep, 2) if u not in graph[v]],
                    "rows": rows}
        _same(received, expected, "separator table or metadata mismatch at " + x)
        kept.remove(x)
    total = 1
    for scope, factor in factors:
        _require(not scope, "uneliminated variable")
        total *= factor.get((), 0)
    return total, peak


def _check(sides, edges, pins, record):
    """Derive every raw edge, pinned constant, residual list and output field."""
    fields = {"status", "sides", "pins", "raw_edges", "width_limit", "state_limit",
              "states", "residual_mask", "failed_masks", "order", "width", "lists",
              "tables", "count", "witness", "pin_conflicts"}
    _require(type(record) is dict and set(record) == fields, "bad record schema")
    _require(record["status"] in ("sat", "unsat", "uncovered"), "inconclusive record")
    _require(type(record["width_limit"]) is int and 0 <= record["width_limit"] <= 6
             and type(record["state_limit"]) is int and record["state_limit"] >= 0, "bad limits")
    _require(all(type(x) is str for x in sides) and len(set(sides)) == len(sides), "bad sides")
    rank = {x: i for i, x in enumerate(sides)}
    bit = {x: 2**i for i, x in enumerate(sides)}
    _require(type(pins) is dict and all(x in rank and type(c) is int and c in COLORS
                                        for x, c in pins.items()), "bad pins")
    adj = {x: set() for x in sides}
    for a, b in edges:
        _require(a in rank and b in rank and a != b, "invalid real edge")
        adj[a].add(b)
        adj[b].add(a)
    raw = [[a, b] for a in sides for b in sorted(adj[a], key=rank.get) if rank[a] < rank[b]]
    conflicts = [[a, b] for a, b in raw if a in pins and b in pins and pins[a] == pins[b]]
    initial = {x: adj[x].difference(pins) for x in sides if x not in pins}
    start = sum(bit[x] for x in initial)
    lists = {x: sorted(set(COLORS) - {pins[v] for v in adj[x] if v in pins}) for x in initial}
    for field, expected in (("sides", sides), ("raw_edges", raw), ("pins", pins),
                            ("pin_conflicts", conflicts), ("residual_mask", start), ("lists", lists)):
        _same(record[field], expected, field)
    covered = record["status"] != "uncovered"
    _check_search(record, initial, rank, bit, start, covered)
    if not covered:
        for field in ("count", "width", "witness"):
            _same(record[field], None, field)
        _same(record["tables"], [], "unexpected tables")
        return True
    total, peak = _replay_factors(initial, rank, lists, record["order"], record["tables"])
    if conflicts:
        total = 0
    _same(record["width"], peak, "actual width")
    _same(record["count"], total, "count")
    _same(record["status"], "sat" if total else "unsat", "status")
    witness = record["witness"]
    if not total:
        _same(witness, None, "unexpected witness")
    else:
        _require(type(witness) is dict and set(witness) == set(sides)
                 and all(type(a) is int and a in COLORS for a in witness.values())
                 and all(witness[x] == a for x, a in pins.items())
                 and all(witness[a] != witness[b] for a, b in raw), "invalid witness")
    return True


def check(sides, edges, pins, record):
    """Return True for a conclusive verified record, else raise ValueError.

    The caller binds any required width and state-limit policy separately.
    This function checks proof consistency under the limits in the record.
    No propagation, oracle, or elimination producer is imported.
    """
    try:
        return _check(list(sides), edges, pins, record)
    except (TypeError, KeyError, IndexError, AttributeError, OverflowError) as exc:
        raise ValueError("malformed certificate or inputs") from exc
