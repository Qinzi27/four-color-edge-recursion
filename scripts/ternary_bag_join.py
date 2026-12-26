"""Join finite four-color relations on a supplied width-at-most-two tree.

The variables are distinct face identifiers. Bag co-membership does not
create a real inequality. Supply *every* intended relation separately.
"""

from itertools import product


def _require(ok, reason):
    """Keep certificate checks enabled even when Python assertions are disabled."""
    if not ok:
        raise ValueError(reason)


def _tree(vertices, bags, edges):
    """Validate coverage, tree structure and the running-intersection property."""
    n = len(bags)
    _require(n > 0 and len(edges) == n - 1, "tree size")
    locations = {x: [] for x in vertices}
    for i, bag in enumerate(bags):
        _require(1 <= len(bag) <= 3 and len(set(bag)) == len(bag), "bag size")
        for x in bag:
            _require(x in locations, "unknown variable")
            locations[x].append(i)
    adj = [[] for _ in bags]
    for i, j in edges:
        _require(all(type(k) is int and 0 <= k < n for k in (i, j)) and i != j, "tree edge")
        adj[i].append(j)
        adj[j].append(i)
    parent, order = {0: None}, [0]
    for i in order:
        for j in sorted(adj[i]):
            if j not in parent:
                parent[j] = i
                order.append(j)
    _require(len(order) == n, "not a tree")
    # A nonempty subset in a tree is connected iff it has one topmost node.
    for x, ids in locations.items():
        _require(sum(parent[i] is None or x not in bags[parent[i]] for i in ids) == 1,
                 "variable missing or disconnected")
    return order, parent


def join_bags(domains, bags, edges, constraints):
    """Return exact bag rows, separator receipts, and a deterministic witness.

    domains maps variable names to subsets of colors 1..4. bags are ordered
    lists of names. The tree is given as pairs of bag indices. Each constraint
    is (ordered scope, allowed rows), including real edges and module tables.
    The caller is responsible for the semantic validity of these inputs.
    """
    _require(all(type(x) is str for x in domains), "variable name")
    for values in domains.values():
        _require(all(type(a) is int and 1 <= a <= 4 for a in values), "bad color")
    order, parent = _tree(domains, bags, edges)
    rows = [set(product(*(domains[x] for x in bag))) for bag in bags]
    owners = []
    for scope, allowed in constraints:
        _require(1 <= len(scope) <= 3 and len(set(scope)) == len(scope), "scope")
        i = next((i for i, bag in enumerate(bags) if set(scope) <= set(bag)), None)
        _require(i is not None, "uncovered relation")
        owners.append(i)
        cols = tuple(bags[i].index(x) for x in scope)
        table = set()
        for values in allowed:
            _require(len(values) == len(scope) and all(type(a) is int and 1 <= a <= 4
                     for a in values), "invalid table")
            table.add(tuple(values))
        rows[i] = {r for r in rows[i] if tuple(r[k] for k in cols) in table}
    messages = []

    def restrict(i, j):
        """Semijoin the receiver on whole shared tuples, even for empty scopes."""
        shared = [x for x in bags[i] if x in bags[j]]
        left, right = [[bags[k].index(x) for x in shared] for k in (i, j)]
        keys = {tuple(r[k] for k in left) for r in rows[i]}
        rows[j] = {r for r in rows[j] if tuple(r[k] for k in right) in keys}
        messages.append({"from": i, "to": j, "scope": shared, "keys": sorted(keys)})

    # An upward pass certifies each row against its descendants. A downward
    # pass removes the rows lacking a compatible assignment outside the subtree.
    for i in reversed(order[1:]):
        restrict(i, parent[i])
    for i in order[1:]:
        restrict(parent[i], i)
    witness = None
    if rows[0]:
        witness = {}
        for i in order:
            # The already assigned variables in a new bag lie in its parent.
            row = min(r for r in rows[i] if all(x not in witness or witness[x] == a
                                               for x, a in zip(bags[i], r)))
            witness.update(zip(bags[i], row))
    return {"owners": owners, "messages": messages, "rows": [sorted(r) for r in rows],
            "status": "sat" if witness is not None else "unsat", "witness": witness}
