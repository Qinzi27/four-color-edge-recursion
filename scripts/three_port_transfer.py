"""Exact three-terminal transfers for anchored bipyramids with attached trees.

Only original list membership and edge inequality are modeled. The constructor
takes the core names, one parent per noncore vertex, and all raw unary lists.
Other contacts, including edges between branches, are outside this contract.
"""

from itertools import product

from scripts.rim_projection import K, RimProjection


class ThreePortTransfer:
    """Reuse one core projection while testing triples at arbitrary tree depth."""

    def __init__(self, *, r, h, rim, t, parent, lists):
        """Validate the rooted forest, project each branch, and anchor r."""
        core = [r, h, *rim]
        if (len(core) < 5 or len(set(core)) != len(core)
                or set(core) & set(parent) or set(core) | set(parent) != set(lists)
                or not set(parent.values()) <= set(lists)
                or any(type(x) is not str for x in lists)):
            raise ValueError("bad core or tree incidence")
        if type(t) is not int or t not in K:
            raise ValueError("anchor color")
        self.lists = {x: frozenset(d) for x, d in lists.items()}
        if any(type(a) is not int or a not in K for d in self.lists.values() for a in d):
            raise ValueError("bad color")
        self.lists[r] &= {t}
        self.r = r
        self.index = {x: i for i, x in enumerate(core[1:])}
        self.children = {x: [] for x in lists}
        for x, p in parent.items():
            self.children[p].append(x)
        self.root = {x: x for x in core}
        order = list(core)
        for x in order:
            for y in self.children[x]:
                self.root[y] = self.root[x]
                order.append(y)
        if len(order) != len(lists):
            raise ValueError("cycle in parent map")
        self.postorder = order[::-1]
        base = self._project(set(core), {})
        self.ready = bool(base[r])
        self.projection = RimProjection([base[x] for x in core[1:]], t=t)

    def _project(self, roots, pins):
        """Project all simultaneous pins of each affected tree to its root."""
        allowed = {}
        for x in self.postorder:
            if self.root[x] not in roots:
                continue
            colors = self.lists[x]
            if x in pins:
                colors = colors & {pins[x]}
            for y in self.children[x]:
                # Different children need independent witnesses, but descendants
                # of one child already share its single chosen color.
                colors = {a for a in colors if allowed[y] - {a}}
            allowed[x] = colors
        return allowed

    def accepts(self, pins):
        """Return true iff this partial assignment extends to the entire module."""
        if len(pins) > 3 or set(pins) - self.lists.keys():
            raise ValueError("expected at most three known vertices")
        if not self.ready or any(type(a) is not int or a not in self.lists[x]
                                 for x, a in pins.items()):
            return False
        roots = {self.root[x] for x in pins}
        feasible = self._project(roots, pins)
        if self.r in roots and not feasible[self.r]:
            return False
        keys = sorted(roots - {self.r})
        # At most 4^3 tuples. Unaffected trees were incorporated in the
        # baseline lists and need no rechecking when these pins are imposed.
        return any(self.projection.accepts(dict(zip((self.index[x] for x in keys), word)))
                   for word in product(*(sorted(feasible[x]) for x in keys)))

    def table(self, terminals):
        """Return (ordered scope, rows) in the input format of join_bags."""
        names = list(terminals)
        if len(names) != 3 or len(set(names)) != 3 or not set(names) <= self.lists.keys():
            raise ValueError("expected three distinct known terminals")
        rows = [list(w) for w in product(range(1, 5), repeat=3)
                if self.accepts(dict(zip(names, w)))]
        return names, rows
