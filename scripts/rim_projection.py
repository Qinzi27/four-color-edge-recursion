"""Exact interfaces for a four-color bipyramid with one pinned apex.

Index 0 is h, indices 1..n run cyclically around the rim. The opposite
apex r has color t and is omitted. Only independent lists and true-edge
inequalities are allowed. An attached tree must be projected to its root
before using this module. No hidden tree vertex may be a terminal here.

This is a separate certificate constructor, never an oracle for the
project's frozen structural propagation or decision algorithm.
"""

from itertools import combinations

K = frozenset(range(1, 5))


def advance(previous, domain):
    """Image of a nonempty color set under one inequality and a target list."""
    if not previous:
        return frozenset()
    return domain if len(previous) >= 2 else domain - previous


def bit(a, b):
    """One ordered color pair in a 4 by 4 bit matrix."""
    return 1 << (4*(a-1)+b-1)


class RimProjection:
    """Compute exact unary and pair scopes by paths, never by enumerating solutions."""

    def __init__(self, lists, t=2):
        """Build masks in both orders. Reject any color outside the four-name model."""
        if len(lists) < 4 or type(t) is not int or t not in K:
            raise ValueError("need a cycle and a pinned apex")
        self.t = t
        self.n = len(lists)-1
        raw = [frozenset(row) for row in lists]
        if any(type(c) is not int or c not in K for row in raw for c in row):
            raise ValueError("invalid color")
        self.lists = [raw[0]] + [row-{t} for row in raw[1:]]
        self.pairs = [[0]*len(lists) for _ in lists]
        for q in sorted(self.lists[0]):
            self._slice(q)
        self.domains = [[a for a in range(1, 5) if row[i] & bit(a, a)]
                        for i, row in enumerate(self.pairs)]
        self.active = []
        if self.n % 2 == 0 and t in self.lists[0]:
            for q in sorted(self.lists[0]-{t}):
                if all(K-{t, q} <= domain for domain in self.lists[1:]):
                    self.active.append(q)

    def _slice(self, q):
        """Condition on h=q and one start color. Join the two independent arcs."""
        n = self.n
        allowed = [d-{q} for d in self.lists]
        for i in range(1, n+1):
            order = [(i-1+j) % n+1 for j in range(n)]
            for a in allowed[i]:
                start = frozenset([a])
                forward = [start]
                for v in order[1:]:
                    forward.append(advance(forward[-1], allowed[v]))
                if not advance(forward[-1], start):
                    continue
                self.pairs[0][0] |= bit(q, q)
                self.pairs[0][i] |= bit(q, a)
                self.pairs[i][0] |= bit(a, q)
                self.pairs[i][i] |= bit(a, a)
                reverse = start
                for j in range(n-1, 0, -1):
                    v = order[j]
                    reverse = advance(reverse, allowed[v])
                    for b in forward[j] & reverse:
                        self.pairs[i][v] |= bit(a, b)

    def _pieces(self, rim, q):
        """Delete a gap edge exactly when its open arc can use q.

        With two observed vertices there are two separate arcs. Preserving
        either one is enough to propagate their alternating orientation.
        """
        uncut = {i: set() for i in rim}
        for i, j in zip(rim, rim[1:]+rim[:1]):
            middle = ((i-1+d) % self.n + 1 for d in range(1, (j-i) % self.n))
            if not any(q in self.lists[v] for v in middle):
                uncut[i].add(j)
                uncut[j].add(i)
        pieces, unseen = [], set(rim)
        while unseen:
            stack, part = [min(unseen)], []
            while stack:
                i = stack.pop()
                if i in unseen:
                    unseen.remove(i)
                    part.append(i)
                    stack.extend(uncut[i])
            pieces.append(sorted(part))
        return pieces

    def certificate(self, observed, k=3):
        """Return a minimum family of additional scopes, relative to all exact pairs."""
        sites = sorted(observed)
        if (type(k) is not int or k < 3 or len(set(sites)) != len(sites)
                or any(type(v) is not int or not 0 <= v <= self.n for v in sites)):
            raise ValueError("bad terminal set or arity")
        rim = [v for v in sites if v]
        pieces = []
        if 0 in sites and len(rim) >= 2 and self.active:
            pieces = self._pieces(rim, self.active[0])
            if any(self._pieces(rim, q) != pieces for q in self.active[1:]):
                raise ValueError("simultaneously active colors must give identical gaps")
        scopes = []
        if len(pieces) > 1:
            others = [p[0] for p in pieces[1:]]
            scopes = [[0, pieces[0][0], *others[j:j+k-2]] for j in range(0, len(others), k-2)]
        return {"sites": sites, "pieces": pieces, "scopes": scopes,
                "predicted_extra": len(self.active)*(2**len(pieces)-2) if pieces else 0}

    def check_scope(self, scope, values):
        """Conditional parity is used only alongside exact unary and binary support."""
        if values[0] == self.t:
            return True
        first = scope[1]
        return all((values[first] == values[i]) == ((first-i) % 2 == 0)
                   for i in scope[2:])

    def accepts(self, values, k=3):
        """Decide a partial assignment, with no auxiliary face or externally supplied witness."""
        plan = self.certificate(values, k)
        if not self.domains[0] or any(type(a) is not int or a not in self.domains[i]
                                      for i, a in values.items()):
            return False
        if any(not self.pairs[i][j] & bit(values[i], values[j])
               for i, j in combinations(plan["sites"], 2)):
            return False
        return all(self.check_scope(scope, values) for scope in plan["scopes"])

    def pair_join(self, observed):
        """Generate the pair relaxation for small diagnostics, in terminal order."""
        sites = self.certificate(observed)["sites"]

        def visit(word):
            """Visit only words supported by all previously instantiated pairs."""
            if len(word) == len(sites):
                yield word
                return
            v = sites[len(word)]
            for b in self.domains[v]:
                if all(self.pairs[i][v] & bit(a, b) for i, a in zip(sites, word)):
                    yield from visit(word+(b,))

        if self.domains[0]:
            yield from visit(())
