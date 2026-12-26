"""Offline replay of contact identities, decompositions, trials and exact counts.

No production solver is used. Archived choices are read only as questions.
The separate elimination checker uses fill boundaries and literal factors.
This file also enumerates legal words directly from original line shores.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from itertools import combinations, product
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.check_elimination_certificate import check
from scripts.verify_coverage import (
    STEM, COLORS, load_cases, path, questions, read_report, reference, require, write_new,
)


def graph(c, p):
    """Read raw shores independently and check edge provenance, ignoring point contacts."""
    raw = c["raw"]
    v, pins = raw["sides"], raw["anchors"]
    require(not raw["states"] and len(set(v)) == len(v), "not original")
    lines, bridges = {}, []
    require(len({s["id"] for s in raw["lines"]}) == len(raw["lines"]), "reused line")
    for s in raw["lines"]:
        a, b = s["left"], s["right"]
        require(a in v and b in v, "unknown endpoint")
        if a != b:
            require(s["kind"] == "separator", "wrong separator")
            lines.setdefault(tuple(sorted([a, b])), []).append(s["id"])
        else:
            require(s["kind"] == "bridge", "wrong bridge")
            bridges.append(s["id"])
    edges = [list(e) for e in sorted(lines)]
    require(p["data"] == dict(sides=v, anchors=pins, bridges=bridges, edges=edges,
                              line_ids=[lines[e] for e in sorted(lines)]), "provenance")
    if c["edges"] is not None:
        require(sorted(sorted((v.index(a), v.index(b))) for a, b in edges) ==
                sorted(sorted(e) for e in c["edges"]), "geometry edges")
    return v, edges, pins


def enumerate_words(v, edges, pins):
    """Use raw face order with only first-violation pruning. No graph reductions."""
    past = {x: [] for x in v}
    for a, b in edges:
        if v.index(a) > v.index(b):
            a, b = b, a
        past[b].append(a)
    word, words = {}, []

    def visit(i):
        """Each legal extension has exactly one path through this recursion."""
        if i == len(v):
            words.append(word.copy())
            return
        x = v[i]
        for a in [pins[x]] if x in pins else COLORS:
            if all(word[y] != a for y in past[x]):
                word[x] = a
                visit(i+1)
        word.pop(x, None)

    visit(0)
    return words


def filter_words(words, pins):
    """Filter on hard commitments shared with this scope."""
    return [w for w in words if all(w[x] == a for x, a in pins.items() if x in w)]


def project(words, scope):
    """Compute the exact set of boundary words, retaining the empty tuple if feasible."""
    return [list(r) for r in sorted({tuple(w[x] for x in scope) for w in words})]


def connected(s, edges):
    """Check connectivity on exactly the specified vertices."""
    if not s:
        return False
    reach = {min(s)}
    while True:
        old = len(reach)
        for a, b in edges:
            if a in s and b in s and (a in reach or b in reach):
                reach.update((a, b))
        if len(reach) == old:
            return reach == s


def verify_blocks(v, edges, pins, p):
    """Check all emitted templates, including every induced edge and pendant path."""
    locations = {}
    for j, b in enumerate(p["blocks"]):
        r, h, rim, parent = (b[k] for k in ("r", "h", "rim", "parent"))
        core = {r, h, *rim}
        inside = core | set(parent)
        require(r in pins and len(rim) >= 3 and len(core) == len(rim)+2 and
                not core & parent.keys() and inside <= set(v) and sorted(inside) == b["vertices"],
                "core identities")
        want = [(a, y) for a in (r, h) for y in rim]+list(zip(rim, rim[1:]+rim[:1]))
        for x in parent:
            chain = set()
            y = x
            while y not in core:
                require(y in parent and y not in chain, "parent cycle")
                chain.add(y)
                y = parent[y]
            want.append((x, parent[x]))
        require(sorted(sorted(e) for e in want) == [e for e in edges if set(e) <= inside],
                "induced internal contacts")
        boundary = set()
        for edge in edges:
            if len(inside & set(edge)) == 1:
                boundary.update(inside & set(edge))
        require(b["boundary"] == sorted(boundary) and b["ports"] == sorted(boundary-set(pins)),
                "interior edge escapes")
        locations[j] = inside
    allowed = [j for j in locations if len(p["blocks"][j]["ports"]) <= 3]
    require(p["eligible"] == allowed and p["limit"] == 4096, "block policy")
    return locations


def partition(v, edges, pins, p, loc, choice):
    """Rebuild every edge owner by containment and retain only genuine exterior edges."""
    if any(loc[a] & loc[b] for a, b in combinations(choice, 2)):
        return None
    live = set(v)-set(pins)
    marks = set()
    for j in choice:
        ports = p["blocks"][j]["ports"]
        live -= loc[j]-set(ports)
        marks.update(combinations(ports, 2))
    owner, links = [], []
    for edge in edges:
        k = next((j for j in choice if set(edge) <= loc[j]), None)
        owner.append(k)
        if k is None:
            require(set(edge) <= live | set(pins), "unaccounted interaction")
            if set(edge) <= live:
                links.append(edge)
    return dict(selected=list(choice), edge_owner=owner, exterior=sorted(live), external_edges=links,
                marks=[list(e) for e in sorted(marks)])


def minor(layout, t):
    """Verify each rejected order by replaying the stated degree-two minor operations."""
    verts = set(layout["exterior"])
    edges = {frozenset(e) for e in layout["external_edges"]+layout["marks"]}
    for x, nb in t["steps"]:
        actual = {y for y in verts if frozenset((x, y)) in edges}
        require(x in verts and sorted(actual) == nb and len(nb) <= 2, "illegal contraction")
        verts.remove(x)
        edges = {e for e in edges if x not in e}
        if len(nb) == 2:
            edges.add(frozenset(nb))
    adj = {x: sorted(y for y in verts if frozenset((x, y)) in edges) for x in verts}
    require(t["status"] == "blocked" and t["minor"] == adj and adj and
            min(map(len, adj.values())) >= 3, "invalid minor")


def verify_plan(v, edges, pins, p):
    """Independently replay failed selections, bags and the running intersection test."""
    loc = verify_blocks(v, edges, pins, p)
    options = p["eligible"]
    seq = (s for k in range(len(options), -1, -1) for s in combinations(options, k))
    require(p["attempts"] == len(p["rejections"])+int(p["layout"] is not None)
            and p["attempts"] <= 4096, "attempt budget")
    for error in p["rejections"]:
        choice = next(seq)
        require(error["selected"] == list(choice), "skipped choice")
        trial = partition(v, edges, pins, p, loc, choice)
        if trial is None:
            require(error["reason"] == "overlap", "invalid overlap")
        else:
            require(error["reason"] == "width", "invalid rejection")
            minor(trial, error["torso"])
    lay = p["layout"]
    if lay is None:
        require(p["status"] == "uncovered" and next(seq, None) is None, "incomplete")
        return {}
    require(p["status"] == "covered" and partition(v, edges, pins, p, loc, next(seq)) ==
            {k: val for k, val in lay.items() if k != "torso"}, "ownership")
    t = lay["torso"]
    bags, tree = list(map(set, t["bags"])), t["tree"]
    ids = set(range(len(bags)))
    require(t["status"] == "covered" and all(0 < len(b) <= 3 and len(b) == len(t["bags"][i])
            for i, b in enumerate(bags)) and set().union(*bags) == set(lay["exterior"]), "bags")
    require(len(tree) == max(0, len(bags)-1) and (not bags or connected(ids, tree)), "tree")
    for x in lay["exterior"]:
        require(connected({i for i in ids if x in bags[i]}, tree), "running intersection")
    for scope in lay["external_edges"]+[p["blocks"][j]["ports"] for j in lay["selected"]]:
        require(not scope or any(set(scope) <= bag for bag in bags), "scope coverage")
    return {j: enumerate_words([x for x in v if x in loc[j]], [e for e in edges if set(e) <= loc[j]],
                               pins) for j in lay["selected"]}


def verify_strict(p, q, words, local, seen):
    """Validate internal rows, external domains, joins and which tables were recomputed."""
    lay, s = p["layout"], q["strict"]
    if lay is None:
        require(s == {"status": "uncovered"}, "false structural result")
        return
    require(q["width"]["cut"] == [], "covered instance should have width at most three")
    pins = {**p["data"]["anchors"], **q["extra"]}
    constants, rebuilt = [], []
    for j, table in zip(lay["selected"], s["tables"], strict=True):
        b = p["blocks"][j]
        key = (j, tuple((x, pins[x]) for x in b["vertices"] if x in pins))
        if key not in seen:
            seen.add(key)
            rebuilt.append(j)
        rows = project(filter_words(local[j], pins), b["ports"])
        lists = {x: [pins[x]] if x in pins else COLORS for x in b["vertices"]}
        require(table == dict(scope=b["ports"], rows=rows, lists=lists), "local table")
        if not b["ports"] and not rows:
            constants.append(["block", j])
    require(s["rebuilt"] == rebuilt, "rebuild log")
    ext = lay["exterior"]
    dom = {x: [pins[x]] if x in pins else list(COLORS) for x in ext}
    for i, (a, b) in enumerate(p["data"]["edges"]):
        if lay["edge_owner"][i] is not None:
            continue
        if a not in ext and b not in ext and pins[a] == pins[b]:
            constants.append(["edge", i])
        for x, y in [(a, b), (b, a)]:
            if x in ext and y not in ext and pins[y] in dom[x]:
                dom[x].remove(pins[y])
    require(s["constant_conflicts"] == constants and s["exterior_domains"] == dom, "unary lists")
    require(s["status"] == ("sat" if words else "unsat"), "strict status")
    join = s["conditional_exterior"]
    if not constants:
        require(join["status"] == s["status"] and
                join["rows"] == [project(words, bag) for bag in lay["torso"]["bags"]], "bag projections")
        if words:
            require(set(join["witness"]) == set(ext) and filter_words(words, join["witness"]),
                    "exterior witness")
        else:
            require(join["witness"] is None, "unexpected witness")


def verify_width(v, edges, base, w, words, stats):
    """Bind every order proof and every colored branch to the raw question."""
    require((w["max_cut"], w["subset_limit"], w["state_limit"]) == (3, 4096, 50000)
            and w["status"] in ("sat", "unsat"), "inconclusive width query")
    free = [x for x in v if x not in base]
    subsets = (c for k in range(4) for c in combinations(free, k))
    require(len(w["failed"]) < 4096, "budget")

    def replay(pins, record):
        """The order checker does not set the experiment-specific policy."""
        require(record["width_limit"] == 3 and record["state_limit"] == 50000 and
                check(v, edges, pins, record), "elimination record")
        stats["states"] += record["states"]
        stats["table_count"] += len(record["tables"])

    for r in w["failed"]:
        replay({**base, **dict.fromkeys(next(subsets), 1)}, r)
        require(r["status"] == "uncovered", "earlier cut possible")
    cut = w["cut"]
    require(cut == list(next(subsets)), "cut order")
    first, total = None, 0
    for color, r in zip(product(COLORS, repeat=len(cut)), w["branches"], strict=True):
        temporary = dict(zip(cut, color))
        replay({**base, **temporary}, r)
        require(r["count"] == len(filter_words(words, temporary)), "branch count")
        total += r["count"]
        first = first or r["witness"]
    require(w["count"] == total == len(words) and first == w["witness"]
            and (first in words if words else first is None)
            and w["status"] == ("sat" if words else "unsat"), "aggregate count")
    stats["failed_subsets"] += len(w["failed"])
    stats["branches"] += len(w["branches"])
    stats["cut_size_"+str(len(cut))] += 1


def negative(c, result):
    """Corrupt a single field of the three-port pocket certificate in each control."""
    controls = []
    for label in ("edge", "port", "tree", "list", "row", "count", "running_intersection"):
        r = deepcopy(result)
        p, q = r["recognition"], r["queries"][0]
        t = p["layout"]["torso"]
        if label == "edge":
            p["layout"]["edge_owner"][0] = None
        elif label == "port":
            p["blocks"][0]["ports"].pop()
        elif label == "tree":
            t["tree"].pop()
        elif label == "list":
            q["strict"]["tables"][0]["lists"]["S2"] = [1]
        elif label == "row":
            q["strict"]["tables"][0]["rows"].pop()
        elif label == "count":
            q["width"]["branches"][0]["count"] += 1
        else:
            t["tree"][0] = [0, 4]
        try:
            v, edges, pins = graph(c, p)
            local = verify_plan(v, edges, pins, p)
            words = enumerate_words(v, edges, pins)
            verify_strict(p, q, words, local, set())
            verify_width(v, edges, pins, q["width"], words, Counter())
        except (AssertionError, ValueError) as e:
            controls.append([label, str(e)])
            continue
        raise AssertionError("accepted mutation "+label)
    return controls


def verify_case(c, result, stats):
    """Check all current and hypothetical words before comparing any real commitment."""
    p = result["recognition"]
    require(c["input_sha256"] == result["input_sha256"], "case mismatch")
    v, edges, pins = graph(c, p)
    local = verify_plan(v, edges, pins, p)
    words = enumerate_words(v, edges, pins)
    stats["initial_words"] += len(words)
    seen, counts = set(), {}
    first = result["queries"][0]["width"]
    receipt = dict(family=c["family"], strokes=c["strokes"], strict=p["status"],
                   blocks=len(local), cut=first["cut"], branch_counts=[r["count"] for r in first["branches"]],
                   initial=len(words), events=[], tests=len(result["queries"]), stop=c["stop"],
                   first_loss=None, diagnostics=[])
    stats["initial_"+p["status"]] += 1
    stats["initial_with_blocks"] += int(bool(local))
    stats["initial_direct_width3"] += int(not first["cut"])
    for extra, q in zip(questions(c), result["queries"], strict=True):
        require(extra == q["extra"] and not extra.keys() & pins.keys() and extra.keys() <= set(v),
                "wrong hard premise")
        available = filter_words(words, extra)
        verify_width(v, edges, {**pins, **extra}, q["width"], available, stats)
        verify_strict(p, q, available, local, seen)
        counts[tuple(sorted(extra.items()))] = len(available)
        stats["queries"] += 1
        stats[q["width"]["status"]] += 1
        stats["strict_queries"] += int(p["status"] == "covered")
        stats["block_tables"] += len(q["strict"].get("tables", []))
        stats["recompilations_including_initial"] += len(q["strict"].get("rebuilt", []))
        stats["live_port_tables"] += sum(bool(t["scope"]) for t in q["strict"].get("tables", []))
        if not extra or len(extra) == 1:
            continue
        if ((c["family"] == "truncation" and (c["strokes"], set(extra)) in
             [(13, {"S4", "S5"}), (15, {"S6", "S7"})]) or
            (c["family"] == "barrier" and c["strokes"] == 30 and set(extra) <= {"S2", "S10", "S12"})):
            receipt["diagnostics"].append([extra, len(available)])
    ledger = {}
    require(words and c["stop"] == (None if c["source"] == "static" else "solved"), "initial run")
    for i, event in enumerate(c["ledger"]):
        x, a = event["literal"]
        require(event["commitments_before"] == ledger and x not in ledger and x not in pins,
                "stale commitments")
        before = counts[tuple(sorted(ledger.items()))]
        trials = [counts[tuple(sorted({**ledger, x: b}.items()))] for b in COLORS]
        require(sum(trials) == before and a in event["options"], "trial partition")
        support = [j for j in COLORS if trials[j-1]]
        if set(support) != set(event["options"]):
            stats["options_differ"] += 1
        require(event["kind"] in ("commit", "reject"), "unexpected event")
        stats[event["kind"]] += 1
        if event["kind"] == "commit":
            ledger[x] = a
            if before and not trials[a-1] and receipt["first_loss"] is None:
                stats["losses"] += 1
                receipt["first_loss"] = {"index": i, "before_witness": filter_words(
                    words, event["commitments_before"])[0], "after": ledger.copy()}
        require(ledger == event["commitments_after"], "ledger drift")
        receipt["events"].append(dict(before=before, literal=[x, a], options=event["options"],
                                      support=support, trials=trials, after=counts[tuple(sorted(ledger.items()))]))
    return receipt


def main():
    """Bind the checker before opening the producer record, then publish a separate result."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--stem", type=Path, default=STEM)
    args = ap.parse_args()
    start = monotonic()
    index = path(args.stem, "index.json")
    manifest = {"index": reference(index), "sources": [reference(Path(__file__)),
                reference(ROOT/"scripts/check_elimination_certificate.py")]}
    seal = path(args.stem, "checker.json")
    write_new(seal, manifest)
    files = read_report(index)
    for part in ("plan", "producer"):
        require(files[part] == reference(path(args.stem, part+".json.gz")), "changed record")
    plan = load_cases()
    require(plan == read_report(path(args.stem, "plan.json.gz")), "inventory drift")
    run = read_report(path(args.stem, "producer.json.gz"))
    require(run["controls"] == dict(selection="unknown", subset="unknown", order="unknown",
            no_cut="uncovered", wrong_bridge="rejected"), "negative budgets")
    stats = Counter({"commit": 0, "reject": 0, "losses": 0, "options_differ": 0})
    archive = []
    mutations = []
    for c, result in zip(plan["cases"], run["cases"], strict=True):
        archive.append(verify_case(c, result, stats))
        if (c["family"], c["strokes"]) == ("pockets", 16):
            mutations = negative(c, result)
        require(monotonic()-start < 600, "verification incomplete")
    require(len(mutations) == 7 and not stats["losses"], "review failures")
    report = {"status": "passed", "checker": reference(seal), "controls": run["controls"],
              "mutations_rejected": mutations, "totals": dict(stats), "cases": archive,
              "check_seconds": monotonic()-start, "production_seconds": files["seconds"]}
    write_new(path(args.stem, "check.json"), report)
    print(report["totals"], report["check_seconds"], mutations)


if __name__ == "__main__":
    main()
