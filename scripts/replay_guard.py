"""Independently certify a joint-guard trace. This file never calls its producer.

Rebuild directed rows from literal sets without incremental state. Recover
the exact boundary-implied coloring counts and projections, including for
partially assigned query states. A missing layout is never a coloring claim.
"""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.check_quaternary_nogood_chain import _current_selection, _selection_context


def need(ok, message):
    """Keep all validity checks enabled under optimization."""
    if not ok:
        raise ValueError(message)


def same(a, b, label):
    """Distinguish a literal integer from True, even in complex receipts."""
    key = lambda obj: json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    need(key(a) == key(b), label)


def graph(raw):
    """Derive actual inequalities by simple contact and reject all derived state fields."""
    names, pins = raw["sides"], raw.get("anchors", {})
    need(not raw.get("states") and set(raw) <= {"sides", "anchors", "lines", "states", "point_contacts"}
         and len(set(names)) == len(names) and all(type(x) is str for x in names), "raw faces")
    need(all(x in names and type(a) is int and 1 <= a <= 4 for x, a in pins.items()), "anchor")
    edges, seen = set(), set()
    for e in raw["lines"]:
        a, b = names.index(e["left"]), names.index(e["right"])
        need(set(e) == {"id", "left", "right", "kind"} and e["id"] not in seen and
             e["kind"] == ("separator" if a != b else "bridge"), "invalid original line")
        seen.add(e["id"])
        if a != b:
            edges.add((min(a, b), max(a, b)))
    return names, edges, {names.index(x): a for x, a in pins.items()}


def structure(raw, p):
    """Verify tree and incidence axioms directly. No claim of minimality is needed."""
    names, edges, pinned = graph(raw)
    live = set(range(len(names)))-pinned.keys()
    b = p["bags"]
    need(p["status"] == "covered" and b and all(s == sorted(set(s)) for s in b)
         and set().union(*map(set, b)) == live, "bag sites")
    limits = p["limits"]
    need(max(map(len, b)) == p["max_bag"] <= 4+limits["max_cut"]
         and sum(4**len(s) for s in b) == p["cells"] <= limits["cell_limit"]
         and 0 <= p["states"] <= limits["state_limit"] and
         0 < p["subsets"] <= limits["subset_limit"], "budget bounds")
    adj = {i: set() for i in range(len(b))}
    for u, v in p["tree"]:
        need(u != v and u in adj and v in adj and v not in adj[u], "duplicate link")
        adj[u].add(v)
        adj[v].add(u)
    need(sum(map(len, adj.values())) == 2*len(b)-2, "edge count")
    todo, seen = [0], {0}
    for u in todo:
        for v in sorted(adj[u]-seen):
            seen.add(v)
            todo.append(v)
    need(len(seen) == len(b), "connectivity")
    sizes = [len(set(b[i]) & set(b[j])) for i, j in p["tree"]]
    need(max(sizes, default=0) == p["max_separator"] <= 3+limits["max_cut"], "separator bound")
    home = {}
    for x in live:
        loc = {j for j, s in enumerate(b) if x in s}
        # A subforest on r vertices is connected exactly when it has r-1 edges.
        need(sum(u in loc and v in loc for u, v in p["tree"]) == len(loc)-1, "running intersection")
        home[x] = min(loc)
    need(all(any({x, y} <= set(s) for s in b) for x, y in edges if x in live and y in live),
         "lost constraint")
    owners = {}
    for m, piece in enumerate(p["pieces"]):
        cut, order = piece["cut"], piece["order"]
        need(len(cut) <= limits["max_cut"] and len(set(cut+order)) == len(cut+order)
             and sorted(cut+order) == piece["vertices"] and len(piece["bag_ids"]) == max(1, len(order)),
             "piece order")
        local = {v: set() for v in order}
        for x, y in edges:
            if x in local and y in local:
                local[x].add(y)
                local[y].add(x)
        for j, x in zip(piece["bag_ids"], order or [None]):
            need(j in adj and j not in owners, "bag identity")
            owners[j] = m
            if x is None:
                need(b[j] == sorted(cut), "empty piece")
                continue
            nb = local.pop(x)
            need(len(nb) <= 3 and b[j] == sorted([x, *cut, *nb]), "elimination scope")
            for y in nb:
                local[y] = (local[y] | nb)-{x, y}
    need(owners.keys() == adj.keys(), "coverage")
    seams = {tuple(s["edge"]): s["scope"] for s in p["seams"]}
    need(len(seams) == len(p["seams"]), "duplicate seam")
    for i, j in p["tree"]:
        if owners[i] != owners[j]:
            sep = sorted(set(b[i]) & set(b[j]))
            need(seams.pop((i, j)) == sep and len(sep) <= 3 and
                 all((x, y) in edges for x in sep for y in sep if x < y), "clique separator")
    need(not seams, "extra seam")
    return names, edges, pinned, adj, home


def recalibrate(model, bags, extra):
    """Fresh literal arithmetic over local functions, independent of cache updates."""
    names, edges, fixed, adj, home = model
    local = []
    for j, scope in enumerate(bags):
        lists = []
        for i in scope:
            lists.append([extra[names[i]]] if home[i] == j and names[i] in extra else (1, 2, 3, 4))
        universe = set(scope) | fixed.keys()
        internal = [(x, y) for x, y in edges if x in universe and y in universe]
        legal = []
        for w in product(*lists):
            d = {**dict(zip(scope, w)), **fixed}
            if all(d[x] != d[y] for x, y in internal):
                legal.append({x: d[x] for x in scope})
        local.append(legal)
    overlap = {(u, v): sorted(set(bags[u]) & set(bags[v])) for u in adj for v in adj[u]}

    @lru_cache(None)
    def project(j, excluded):
        """Explicit literal sets for the sender component on the edge j to excluded."""
        cols = bags[j] if excluded is None else overlap[j, excluded]
        children = [(overlap[j, h], project(h, j)) for h in adj[j] if h != excluded]
        out = {}
        for d in local[j]:
            value = 1
            atoms = set(d.items())
            for pos, table in children:
                key = tuple(d[x] for x in pos)
                if key not in table:
                    value = 0
                    break
                value *= table[key][0]
                atoms.update(table[key][1])
            if value:
                key = tuple(d[x] for x in cols)
                current = out.setdefault(key, [0, set()])
                current[0] += value
                current[1].update(atoms)
        return out

    tables = {(u, v): project(u, v) for u in adj for v in adj[u]}
    full = [project(u, None) for u in adj]
    totals = {sum(n for n, _ in t.values()) for t in full}
    need(len(totals) == 1, "independent counts differ")
    total = totals.pop()
    counts, pairs = [[0]*4 for _ in names], [[0]*len(names) for _ in names]
    for x in range(len(names)):
        j = home.get(x, 0)
        for word, (mass, atoms) in full[j].items():
            a = fixed[x] if x in fixed else word[bags[j].index(x)]
            counts[x][a-1] += mass
            for y, c in atoms | set(fixed.items()):
                pairs[x][y] |= 1 << (4*(a-1)+c-1)
    domains = [[a+1 for a, n in enumerate(row) if n] for row in counts]
    return tables, dict(count=total, counts=counts, domains=domains, relations=pairs)


def verify_delta(model, previous_pins, extra, previous, current, saved):
    """Check the complete directed channel cache, not merely a final coloring."""
    names, _, _, adj, home = model
    dirty = set(adj) if previous_pins is None else {
        j for x, j in home.items() if previous_pins.get(names[x]) != extra.get(names[x])}
    changed = {(a, b) for (a, b), t in current.items() if previous.get((a, b)) != t}
    records = []
    for a, b in sorted(changed):
        table = current[a, b]
        emitted = [[list(k), n, sum(1 << (4*x+c-1) for x, c in facts)]
                   for k, (n, facts) in sorted(table.items())]
        records.append([a, b, emitted])
    same(saved["messages"], records, "message evidence")
    rebuilt = sorted([a, b] for a, b in current if a in dirty
                     or any((v, a) in changed for v in adj[a]-{b}))
    same(sorted(saved["rebuilt"]), rebuilt, "cache invalidation")
    same(saved["dirty"], sorted(dirty), "changed homes")
    same(saved["refreshed"], sorted(dirty | {b for a, b in changed}), "belief refresh")
    return len(rebuilt), len(current)-len(rebuilt)


def verify_run(raw, geometry, r, truth=None):
    """Validate covered traces. Uncovered declarations supply no proof of impossibility."""
    need(r["version"] == "joint-guard-v1" and r["oracle_feedback"] is False, "version")
    p = r["plan"]
    if p["status"] != "covered":
        need(r["status"] == "unknown" and r["colors"] is None and not r["steps"]
             and p["status"] == "unknown" and r["reason"] == p["reason"], "uncovered semantics")
        return {"status": "unknown", "reason": r["reason"]}
    m = structure(raw, p)
    names, edges, fixed = m[:3]
    context = _selection_context({"geometry": geometry})
    if context is not None:
        model = context[0]
        darts = model.plane_map.face_of_dart
        need(names == ["S"+str(i) for i in range(len(model.plane_map.faces))], "geometry order")
        actual = {e["id"]: (e["left"], e["right"]) for e in raw["lines"]}
        expected = {"E"+str(i): (names[darts[2*i]], names[darts[2*i+1]])
                    for i, edge in enumerate(geometry["edges"]) if not edge.get("virtual")}
        need(actual == expected, "geometry differs")
    stats = {"status": r["status"], "commits": 0, "rebuilt": 0, "reused": 0, "changed": 0,
             "bags": len(p["bags"]), "max_separator": p["max_separator"],
             "piece_cuts": [len(x["cut"]) for x in p["pieces"]], "counts": []}
    pins, prev, last, predicted = {}, {}, None, None
    need(r["steps"], "missing initial")
    for k, step in enumerate(r["steps"]):
        same(step["before"], pins, "commitment history")
        tables, exact = recalibrate(m, p["bags"], pins)
        got = step["projection"]
        same({x: got[x] for x in exact}, exact, "projection")
        if truth is not None:
            same(exact, truth(pins), "raw enumeration")
        n, reuse = verify_delta(m, last, pins, prev, tables, got["delta"])
        prev, last = tables, dict(pins)
        stats["rebuilt"] += n
        stats["reused"] += reuse
        stats["changed"] += len(got["delta"]["messages"])
        z = exact["count"]
        stats["counts"].append(z)
        need(predicted is None or z == predicted > 0, "extension lost")
        ds = exact["domains"]
        if z > 1 and k < r["step_limit"]:
            need(k+1 < len(r["steps"]), "missing decision")
            i, sel = _current_selection({"document": raw, "domains": ds}, context)
            same(step["selection"], sel, "priority")
            a = min(ds[i])
            same(step["choice"], [names[i], a], "unsafe choice")
            predicted = exact["counts"][i][a-1]
            need(0 < predicted < z and names[i] not in pins, "progress")
            pins[names[i]] = a
            stats["commits"] += 1
        else:
            need(k == len(r["steps"])-1 and step["choice"] is None and step["selection"] is None,
                 "extra decision")
            expected = "unsat" if not z else "solved" if z == 1 else "unknown"
            need(r["status"] == expected, "wrong final status")
            if z == 1:
                w = [d[0] for d in ds]
                same(r["colors"], dict(zip(names, w)), "false witness")
                need(all(w[a] != w[b] for a, b in edges) and all(w[x] == a for x, a in fixed.items())
                     and all(w[names.index(x)] == a for x, a in pins.items()), "invalid full coloring")
            else:
                need(r["colors"] is None and (not z or r["reason"] == "step-limit"), "false answer")
    return stats


def main():
    """Check an exported guard CLI certificate, reporting an unknown as inconclusive."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("file", type=Path)
    args = ap.parse_args()
    data = json.loads(args.file.read_text(encoding="utf-8-sig"))
    report = verify_run(data["raw"], data["geometry"], data["result"])
    print(report)
    return int(report["status"] == "unknown")


if __name__ == "__main__":
    raise SystemExit(main())
