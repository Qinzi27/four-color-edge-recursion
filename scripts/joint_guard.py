"""Calibrated exact selection on face-contact maps, with no external oracle.

A directed separator row stores its number of extensions and the union of
single face/color facts realized on that side.  At any face's home bag,
conditioning on a local word before pooling those unions recovers *all*
ordered binary supports. Never form arbitrary pairs within a pooled union.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.automatic_blocks import K, contacts, adjacency, require
from scripts.guard_decomposition import compile_plan
from scripts.quaternary_low_color import _schedule_context, _select_side

VERSION = "joint-guard-v1"


def literal(i, a):
    """Encode face index i and named color a as one bit."""
    return 1 << (4*i+a-1)


class JointGuard:
    """Keep one static bag tree. Add or retract hard pins only at their home bags."""

    def __init__(self, raw, **limits):
        """Prepare a geometry-independent index of genuine edges and anchor lists."""
        data = contacts(raw)
        self.sides = data["sides"]
        self.index = {v: i for i, v in enumerate(self.sides)}
        self.anchors = {self.index[x]: a for x, a in data["anchors"].items()}
        self.edges = [(self.index[x], self.index[y]) for x, y in data["edges"]]
        self.plan = compile_plan(raw, **limits)
        if self.plan["status"] != "covered":
            return
        self.bags = self.plan["bags"]
        self.nb = {i: sorted(s) for i, s in adjacency(range(len(self.bags)), self.plan["tree"]).items()}
        self.home = {}
        for j, bag in enumerate(self.bags):
            for i in bag:
                self.home.setdefault(i, j)
        self.local = [[(k, x) for k, x in enumerate(b) if self.home[x] == j]
                      for j, b in enumerate(self.bags)]
        # Store a bottom-up pass followed by its reverse. Each channel is written once.
        order, parent = [0], {0: None}
        for j in order:
            for h in self.nb[j]:
                if h != parent[j]:
                    parent[h] = j
                    order.append(h)
        self.routes = [(j, parent[j]) for j in reversed(order[1:])]
        self.routes += [(parent[j], j) for j in order[1:]]
        self.base = [self._base(j, bag) for j, bag in enumerate(self.bags)]
        self.messages, self.beliefs, self.pins = {}, {}, None

    def _base(self, j, bag):
        """Materialize legal bag words and keys. Repeated true-edge tests are Boolean."""
        if any(a in self.anchors and b in self.anchors and self.anchors[a] == self.anchors[b]
               for a, b in self.edges):
            return []
        pairs = [(bag.index(a), bag.index(b)) for a, b in self.edges if a in bag and b in bag]
        allowed = []
        for x in bag:
            forbidden = {self.anchors[v] for a, b in self.edges for u, v in ((a, b), (b, a))
                         if u == x and v in self.anchors}
            allowed.append([c for c in K if c not in forbidden])
        keys = {k: [i for i, x in enumerate(bag) if x in self.bags[k]] for k in self.nb[j]}
        rows = []
        for w in product(*allowed):
            if any(w[a] == w[b] for a, b in pairs):
                continue
            bits = sum(literal(x, a) for x, a in zip(bag, w))
            # Intersection order is the same on both sides because both bags are sorted.
            rows.append((w, bits, {k: tuple(w[i] for i in indices) for k, indices in keys.items()}))
        return rows

    def _pool(self, j, dest, pins):
        """Sum alternatives. Only a nonempty product of independent sides carries facts."""
        table = {}
        restrictions = [(k, pins[x]) for k, x in self.local[j] if x in pins]
        senders = [(k, self.messages[k, j]) for k in self.nb[j] if k != dest]
        for word, facts, keys in self.base[j]:
            if any(word[k] != a for k, a in restrictions):
                continue
            mass = 1
            for k, incoming in senders:
                match = incoming.get(keys[k])
                if match is None:
                    break
                mass *= match[0]
                facts |= match[1]
            else:
                key = word if dest is None else keys[dest]
                tot, bits = table.get(key, (0, 0))
                table[key] = (tot+mass, bits | facts)
        return table

    def condition(self, extra):
        """Recalibrate under the entire current commitment dictionary, including rollbacks.

        A sender never reads its recipient's message. Changing that recipient alone
        leaves this direction cached. Equal outputs stop invalidation, comparing
        both mass and support, not just the number of rows or extensions.
        """
        require(self.plan["status"] == "covered", "no covered plan")
        require(isinstance(extra, dict) and all(x in self.index and self.index[x] not in self.anchors
                and type(a) is int and a in K for x, a in extra.items()), "invalid premise")
        new = {self.index[x]: a for x, a in extra.items()}
        dirty = set(self.nb) if self.pins is None else {
            j for x, j in self.home.items() if self.pins.get(x) != new.get(x)}
        changed, rebuilt = set(), []
        for j, k in self.routes:
            if j in dirty or any((h, j) in changed for h in self.nb[j] if h != k):
                table = self._pool(j, k, new)
                rebuilt.append([j, k])
                if self.messages.get((j, k)) != table:
                    self.messages[j, k] = table
                    changed.add((j, k))
        refreshed = sorted(dirty | {k for j, k in changed})
        for j in refreshed:
            self.beliefs[j] = self._pool(j, None, new)
        self.pins = new
        projected = self._projections()
        projected["delta"] = {
            "dirty": sorted(dirty), "rebuilt": rebuilt, "refreshed": refreshed,
            "messages": [[j, k, [[list(key), mass, bits] for key, (mass, bits) in sorted(
                         self.messages[j, k].items())]] for j, k in sorted(changed)]}
        return projected

    def _projections(self):
        """Group bag words by each home literal. Its partners are exactly the union bits."""
        n = len(self.sides)
        totals = {sum(m for m, _ in b.values()) for b in self.beliefs.values()}
        require(len(totals) == 1, "inconsistent calibrated counts")
        total = totals.pop()
        counts, masks = [[0]*4 for _ in range(n)], [[0]*4 for _ in range(n)]
        fixed = sum(literal(i, a) for i, a in self.anchors.items())
        all_bits = 0
        for j, local in enumerate(self.local):
            for word, (mass, bits) in self.beliefs[j].items():
                all_bits |= bits | fixed
                for pos, x in local:
                    counts[x][word[pos]-1] += mass
                    masks[x][word[pos]-1] |= bits | fixed
        for x, a in self.anchors.items():
            counts[x][a-1] = total
            masks[x][a-1] = all_bits
        require(all(sum(row) == total for row in counts), "incomplete marginals")
        relations = [[sum(((row[a] >> (4*j)) & 15) << (4*a) for a in range(4))
                      for j in range(n)] for row in masks]
        return {"count": total, "counts": counts, "relations": relations,
                "domains": [[a for a in K if row[a-1]] for row in counts]}


def solve(raw, *, geometry=None, step_limit=64, **limits):
    """Apply the original side priority to exact domains, always taking the least support.

    There are no hypothetical color commitments, learned guesses, retries, or calls
    to a raw enumeration checker. A compiler miss returns unknown before a decision.
    """
    require(type(step_limit) is int and step_limit >= 0, "negative decision limit")
    context = _schedule_context(raw, geometry)
    guard = JointGuard(raw, **limits)
    result = {"version": VERSION, "plan": guard.plan, "status": "unknown", "steps": [],
              "step_limit": step_limit, "colors": None, "oracle_feedback": False}
    if guard.plan["status"] != "covered":
        result["reason"] = guard.plan["reason"]
        return result
    pins = {}
    while True:
        data = guard.condition(pins)
        event = {"before": dict(pins), "projection": data, "choice": None, "selection": None}
        if result["steps"]:
            prev = result["steps"][-1]
            i, a = prev["selection"]["side"], prev["choice"][1]
            require(data["count"] == prev["projection"]["counts"][i][a-1] > 0, "lost extension")
        result["steps"].append(event)
        if not data["count"]:
            result["status"] = "unsat"
            return result
        if all(len(d) == 1 for d in data["domains"]):
            colors = [d[0] for d in data["domains"]]
            require(data["count"] == 1 and all(colors[i] != colors[j] for i, j in guard.edges)
                    and all(colors[i] == a for i, a in guard.anchors.items())
                    and all(colors[guard.index[x]] == a for x, a in pins.items()), "invalid witness")
            result.update(status="solved", colors=dict(zip(guard.sides, colors)))
            return result
        if len(pins) == step_limit:
            result["reason"] = "step-limit"
            return result
        choice = _select_side(guard.sides, data["domains"], context)
        if type(choice.get("priority")) is tuple:
            choice["priority"] = list(choice["priority"])
        x, a = choice["side_id"], min(choice["candidate_order"])
        require(x not in pins and 0 < data["counts"][choice["side"]][a-1] < data["count"],
                "commitment must strictly decrease a positive solution count")
        event.update(selection=choice, choice=[x, a])
        pins[x] = a


def main():
    """Accept a project drawing or raw contact file and save a separate JSON trace."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--max-cut", type=int, default=2)
    ap.add_argument("--step-limit", type=int, default=64)
    args = ap.parse_args()
    doc = json.loads(args.input.read_text(encoding="utf-8-sig"))
    geometry = None
    if "strokes" in doc:
        from scripts.coverage_engine import from_drawing
        from scripts.run_octahedron_trajectory import digest, export_geometries
        raw, receipt = from_drawing(doc)
        geometry = export_geometries([{"key": digest(doc), "document": doc}])[0]["geometry"]
        require(digest(geometry) == receipt["geometry_sha256"], "geometry drift")
    else:
        raw = doc
    result = solve(raw, geometry=geometry, max_cut=args.max_cut, step_limit=args.step_limit)
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(dict(raw=raw, geometry=geometry, result=result), f, ensure_ascii=False, separators=(",", ":"))
        f.write("\n")
    print({"status": result["status"], "reason": result.get("reason"),
           "commitments": sum(e["choice"] is not None for e in result["steps"]),
           "initial_count": result["steps"][0]["projection"]["count"] if result["steps"] else None})
    return int(result["status"] == "unknown")


if __name__ == "__main__":
    raise SystemExit(main())
