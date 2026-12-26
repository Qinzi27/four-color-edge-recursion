"""Offline verification from both sides of real separators. Never imported by production."""

from collections import Counter
from hashlib import sha256
import json


def demand(ok):
    """Stop immediately if an independent check detects an inconsistency."""
    if not ok:
        raise ValueError("invalid multiblock evidence")


class Relation:
    """Enumerate whole solutions, then index the words by literal support masks."""

    def __init__(self, raw, vertices, cap, omit=()):
        order = [x for x in raw["sides"] if x in vertices]
        self.edges = set()
        for e in raw["lines"]:
            x, y = e["left"], e["right"]
            if x in order and y in order and x != y and {x, y} not in omit:
                self.edges.add(frozenset((x, y)))
        self.words, self.visits = [], 0
        past = {x: [y for y in order[:i] if {x, y} in self.edges] for i, x in enumerate(order)}
        pins = raw["anchors"]
        w = {}

        def visit(i):
            """Only hard pins and prior true neighbors prune this search."""
            self.visits += 1
            demand(self.visits <= cap)
            if i == len(order):
                self.words.append(w.copy())
                return
            x = order[i]
            for a in [pins[x]] if x in pins else (1, 2, 3, 4):
                if all(w[y] != a for y in past[x]):
                    w[x] = a
                    visit(i+1)

        visit(0)
        self.index = {x: {a: sum(1 << i for i, w in enumerate(self.words) if w[x] == a)
                          for a in (1, 2, 3, 4)} for x in order}
        self.projections = {}

    def mask(self, pins):
        """Drop pins outside this induced subproblem."""
        m = (1 << len(self.words))-1
        for x, a in pins.items():
            if x in self.index:
                m &= self.index[x][a]
        return m

    def rows(self, pins, scope):
        """Project all surviving exact words to the ordered columns of this bag."""
        key = tuple(scope)
        if key not in self.projections:
            proj = {}
            for i, word in enumerate(self.words):
                row = tuple(word[x] for x in scope)
                proj[row] = proj.get(row, 0) | (1 << i)
            self.projections[key] = sorted(proj.items())
        mask = self.mask(pins)
        return [list(row) for row, bits in self.projections[key] if mask & bits]


def verify(plan, geo, archive, deadline):
    """Compare every projection, miss trace, answer and full exterior witness."""
    raw, mapping = geo["adapted"]["contact_document"], geo["mapping"]
    cap = plan["visits"]
    full = Relation(raw, raw["sides"], cap)
    names = lambda ids: [mapping[x] for x in ids]
    relaxed = {k: Relation(raw, raw["sides"], cap, [set(names(k))]) for k in ("aA", "bB")}
    cert = archive["certificate"]
    order = cert["layout"]["selected"]
    bags = cert["layout"]["torso"]["bags"]
    local, ports, seen, old = {}, {}, set(), set()
    for j, roles in zip(order, ("rabcdh", "RABCDH"), strict=True):
        b = cert["blocks"][j]
        demand(set(names(roles)) == set(b["vertices"]) and
               set(names(roles[1:3]+roles[-1])) == set(b["ports"]))
        local[j] = Relation(raw, names(roles), cap)
        ports[j] = b["ports"]
    counts, samples, transcript = Counter(), [], []
    for q, entry in zip(plan["queries"], archive["runs"], strict=True):
        deadline()
        pins = {mapping[x]: c for x, c in q.items()}
        hit = full.mask(pins)
        out = entry["answer"]
        sign = sha256(json.dumps(out, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        demand(sign == entry["reverse_sha256"] == entry["old_sha256"])
        demand(out["status"] == ("sat" if hit else "unsat"))
        changed, legacy = [], []
        for j, table in zip(order, out["tables"], strict=True):
            demand(table["scope"] == ports[j] and table["rows"] == local[j].rows(pins, ports[j]))
            allpins = tuple(sorted((x, a) for x, a in pins.items() if x in local[j].index))
            private = tuple((x, a) for x, a in allpins if x not in ports[j])
            if (j, private) not in seen:
                changed.append(j)
                seen.add((j, private))
            if (j, allpins) not in old:
                legacy.append(j)
                old.add((j, allpins))
        # At most 2*5*5 keys, so no eviction at 128. Alternating two blocks thrashes at 1.
        demand(entry["rebuilt"] == changed and entry["old"] == legacy and entry["reverse"] == order)
        join = out["conditional_exterior"]
        demand(join["rows"] == [full.rows(pins, b) for b in bags])
        demand(join["status"] == out["status"] and not out["constant_conflicts"])
        if hit:
            demand(set(join["witness"]) == set(cert["layout"]["exterior"])
                   and hit & full.mask(join["witness"]))
        else:
            demand(join["witness"] is None)
        gap = not hit and all(rel.mask(pins) for rel in relaxed.values())
        if gap and not samples:
            samples.append(q)
        counts.update({"queries": 1, out["status"]: 1, "local_tables": len(order), "bag_tables": len(bags),
                       "gap_records": int(gap), "old_misses": len(legacy), "new_misses": len(changed),
                       "reverse_misses": len(order)})
        transcript.append(hit.bit_count())

    target = {"c": 3, "d": 4, "A": 3, "B": 4}
    pins = {mapping[x]: a for x, a in target.items()}
    demand(not full.mask(pins))
    controls = {}
    for label, words, extra in [(k, rel, pins) for k, rel in relaxed.items()]+[
            (k, full, {x: a for x, a in pins.items() if x != mapping[k]}) for k in target]:
        support = words.mask(extra)
        demand(support)
        controls[label] = {"count": support.bit_count(),
                           "witness": words.words[(support & -support).bit_length()-1]}
    return dict(totals=dict(counts), timings=archive["timings"], first_gap=samples, controls=controls,
                target=target, answers=transcript, mapping=mapping, layout=cert["layout"],
                initial=len(full.words), raw_visits=full.visits, prefixes=len(geo["prefixes"]))
