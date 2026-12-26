"""Recondition simultaneous three-terminal blocks without recompiling on port changes.

A session is bound to a copy of the original graph and its structural anchors.
Every query specifies the full extra premise, not an update to the previous one.
The memo contains immutable tuples only. No solver or color oracle is consulted.
"""

from collections import OrderedDict
from copy import deepcopy

from scripts.automatic_blocks import K, compile_table, recognize, require
from scripts.ternary_bag_join import join_bags


class PortSession:
    """Solve decision queries on a fixed disjoint-block/width-two certificate."""

    def __init__(self, raw, *, capacity=128, limit=4096):
        require(type(capacity) is int and capacity >= 0, "bad cache size")
        self._plan = recognize(deepcopy(raw), limit)
        self._cache = OrderedDict()
        self.capacity = capacity

    def certificate(self):
        """Return a snapshot. No table shared with the caller can alter the session."""
        return deepcopy(self._plan)

    def _base_rows(self, j, block, pins):
        """Cache only pins that occur strictly outside the exposed coordinates."""
        internal = {v: pins[v] for v in block["vertices"] if v in pins and v not in block["ports"]}
        key = j, tuple(internal.items())
        if key in self._cache:
            self._cache.move_to_end(key)
            return self._cache[key], False
        rows = tuple(map(tuple, compile_table(block, internal)["rows"]))
        if self.capacity:
            self._cache[key] = rows
            if len(self._cache) > self.capacity:
                self._cache.popitem(last=False)
        return rows, True

    def query(self, extra):
        """Filter port colors exactly, then send both directions on entire intersections."""
        p = self._plan
        if p["status"] != "covered":
            return {"status": p["status"]}
        data, layout = p["data"], p["layout"]
        require(isinstance(extra, dict) and all(type(c) is int and c in K
                and x in data["sides"] and x not in data["anchors"] for x, c in extra.items()),
                "invalid extra pins")
        pins = {**data["anchors"], **extra}
        tables, rebuilt, factors, conflicts = [], [], [], []
        for j in layout["selected"]:
            block = p["blocks"][j]
            scope = list(block["ports"])
            base, changed = self._base_rows(j, block, pins)
            if changed:
                rebuilt.append(j)
            keep = [(i, pins[x]) for i, x in enumerate(scope) if x in pins]
            rows = [list(w) for w in base if all(w[i] == a for i, a in keep)]
            tables.append(dict(scope=scope, rows=rows))
            if scope:
                factors.append((scope, rows))
            elif not rows:
                conflicts.append(["block", j])

        # Outer lists include only the pins and the real fixed-neighbor exclusions.
        domains = {v: [pins[v]] if v in pins else list(K) for v in layout["exterior"]}
        unequal = [(a, b) for a in K for b in K if a != b]
        for i, (a, b) in enumerate(data["edges"]):
            if layout["edge_owner"][i] is not None:
                continue
            if a in domains and b in domains:
                factors.append(([a, b], unequal))
            elif a not in domains and b not in domains:
                if pins[a] == pins[b]:
                    conflicts.append(["edge", i])
            else:
                v, z = (a, b) if a in domains else (b, a)
                domains[v] = [c for c in domains[v] if c != pins[z]]
        t = layout["torso"]
        joined = join_bags(domains, t["bags"], t["tree"], factors) if domains else {
            "status": "sat", "witness": {}, "rows": [], "messages": [], "owners": []}
        return {"status": "sat" if joined["status"] == "sat" and not conflicts else "unsat",
                "rebuilt": rebuilt, "tables": tables, "exterior_domains": domains,
                "conditional_exterior": joined, "constant_conflicts": conflicts}
