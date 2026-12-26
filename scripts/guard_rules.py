"""Exhaustively audit static support and incremental separators on labelled graphs."""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from itertools import combinations, product
import gzip
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

STEM = ROOT / "outputs/guard-rules-2026-12-23"
PRIOR = ROOT / "outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz"
COLORS = (1, 2, 3, 4)


def need(ok, reason):
    """Never drop protocol checks under optimized Python."""
    if not ok:
        raise ValueError(reason)


def read(file):
    """Load a sealed JSON receipt."""
    buf = file.read_bytes()
    return json.loads(gzip.decompress(buf) if file.suffix == ".gz" else buf)


def canonical(value):
    """Use type-sensitive JSON for records containing booleans."""
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def save(file, value):
    """Write only fresh receipts."""
    buf = (canonical(value)+"\n").encode()
    with file.open("xb") as handle:
        handle.write(gzip.compress(buf, compresslevel=3, mtime=0) if file.suffix == ".gz" else buf)


def ref(file):
    """Record repository-relative names and file hashes."""
    return {"path": file.resolve().relative_to(ROOT).as_posix(), "sha256": sha256(file.read_bytes()).hexdigest()}


def raw(n, pairs, anchors=None):
    """Create a labelled contact document. Retain repeated lines and bridges."""
    sides = [f"S{i}" for i in range(n)]
    lines = [{"id": "E"+str(k), "left": sides[a], "right": sides[b],
              "kind": "bridge" if a == b else "separator"} for k, (a, b) in enumerate(pairs)]
    return {"sides": sides, "lines": lines, "anchors": anchors or {}, "states": {}, "point_contacts": []}


def manifest():
    """Generate the entire fixed sequence and all negative controls before evaluation."""
    sources = read(PRIOR)["source_sha256"]
    need(len(sources) == 357, "parent manifest")
    for name, value in sources.items():
        need(ref(ROOT/name)["sha256"] == value, "source drift "+name)
    for f in [PRIOR, Path(__file__), ROOT/"docs/GUARD_RULES_PROTOCOL-2026-12-23.md",
              ROOT/"docs/JOINT_GUARD_PROTOCOL-2026-12-23.md"] + [
              ROOT/"scripts"/(s+".py") for s in ("joint_guard", "guard_decomposition", "automatic_blocks",
                  "ternary_elimination", "three_port_transfer", "ternary_bag_join", "rim_projection",
                  "quaternary_low_color")]:
        r = ref(f)
        sources[r["path"]] = r["sha256"]
    cases = []
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            selected = [e for i, e in enumerate(pairs) if mask >> i & 1]
            cases.append({"label": f"n{n}-mask{mask}", "kind": "simple", "raw": raw(n, selected)})
    pin1, both, conflict = {"S0": 1}, {"S0": 1, "S1": 2}, {"S0": 1, "S1": 1}
    bridge = raw(2, [(0, 0), (1, 1)])
    bridge["point_contacts"] = [{"sides": ["S0", "S1"]}]
    for label, problem in [
            ("bridge-and-point", bridge),
            ("repeat", raw(3, [(0, 1), (1, 0), (0, 1), (2, 1)])),
            ("fixed-legal", raw(2, [(0, 1)], both)),
            ("fixed-conflict", raw(2, [(0, 1)], conflict)),
            ("path-pin", raw(4, [(0, 1), (1, 2), (2, 3)], pin1)),
            ("conflict-with-free", raw(4, [(0, 1), (1, 2), (2, 3)], conflict))]:
        cases.append({"label": label, "kind": "control", "raw": problem})
    one = raw(2, [(0, 1)])
    base = one["lines"][0]
    malformed = [
        dict(one, sides=["S0", "S0"]),
        dict(one, lines=[dict(base, left="S2")]),
        dict(one, lines=[base, dict(base, left="S1", right="S0")]),
        dict(one, lines=[dict(base, kind="bridge")]),
        dict(one, lines=[dict(base, right="S0")]),
        dict(one, lines=[dict(base, derived=True)]),
        dict(one, unsupported=True),
        dict(one, states={"S0": [1]}),
        dict(one, anchors={"S0": 0}),
        dict(one, anchors={"S0": True}),
        dict(one, anchors={"S2": 1}),
    ]
    invalid = [{"S2": 1}, {"S0": 1}, {"S1": 0}, {"S1": 5}, {"S1": False}, []]
    return {"sources": sources, "seed": None, "version": "guard-rules-v1", "cases": cases,
            "soft_seconds": 900, "limits": {"max_cut": 2, "state_limit": 50000, "subset_limit": 4096,
            "cell_limit": 2000000, "split": True}, "malformed": malformed,
            "pin_test": {"raw": dict(one, anchors=pin1), "valid": {"S1": 3}, "invalid": invalid},
            "order": "lexicographic 0..4 by nonanchor side, then two empty dictionaries"}


def questions(problem):
    """Give all partial assignments in a fixed order, then reset and repeat."""
    free = [x for x in problem["sides"] if x not in problem["anchors"]]
    for colors in product(range(5), repeat=len(free)):
        yield {x: a for x, a in zip(free, colors) if a}
    yield {}
    yield {}


def produce(plan, start):
    """Invoke the actual incremental code, without calling a separate solver."""
    from scripts.joint_guard import JointGuard, VERSION
    records = []
    for c in plan["cases"]:
        need(monotonic()-start < plan["soft_seconds"], "incomplete production")
        engine = JointGuard(deepcopy(c["raw"]), **plan["limits"])
        need(engine.plan["status"] == "covered", "incomplete coverage "+c["label"])
        answers = [engine.condition(q) for q in questions(c["raw"])]
        records.append({"label": c["label"], "plan": engine.plan, "answers": answers})

    def rejected(operation, x):
        """Only the declared input error qualifies as a clean rejection."""
        try:
            operation(x)
        except ValueError as ex:
            return str(ex)
        return None

    errors = [rejected(JointGuard, x) for x in plan["malformed"]]
    test = plan["pin_test"]
    engine = JointGuard(test["raw"])
    first = engine.condition(test["valid"])
    failures = [{"error": rejected(engine.condition, x), "after": engine.condition(test["valid"])}
                for x in test["invalid"]]
    return {"version": VERSION, "cases": records, "bad_documents": errors, "pin_start": first,
            "bad_pins": failures, "oracle_feedback": False}


def valid_words(variables, edges, pins):
    """Direct product of raw domains with only literal edge comparisons."""
    for colors in product(*[[pins[v]] if v in pins else COLORS for v in variables]):
        word = dict(zip(variables, colors))
        if all(word[a] != word[b] for a, b in edges):
            yield word


def truth(problem, extra):
    """Count legal words from original shores and mark each ordered pair directly."""
    sides = problem["sides"]
    edges = [(e["left"], e["right"]) for e in problem["lines"] if e["left"] != e["right"]]
    counts = [[0]*4 for x in sides]
    masks = [[0]*len(sides) for x in sides]
    total = 0
    for w in valid_words(sides, edges, {**problem["anchors"], **extra}):
        total += 1
        for i, x in enumerate(sides):
            counts[i][w[x]-1] += 1
            for j, y in enumerate(sides):
                masks[i][j] |= 1 << (4*(w[x]-1)+w[y]-1)
    return {"count": total, "counts": counts, "relations": masks,
            "domains": [[a for a in COLORS if row[a-1] > 0] for row in counts]}


def channels(problem, layout):
    """Independently identify the sender side of every directed tree edge."""
    sides, fixed = problem["sides"], problem["anchors"]
    bags = [{sides[i] for i in b} for b in layout["bags"]]
    tree = layout["tree"]
    ids = set(range(len(bags)))
    home = {x: min(j for j in ids if x in bags[j]) for x in sides if x not in fixed}
    need(set().union(*bags) == set(home) and len(tree)+1 == len(bags), "coverage")
    edges = [(e["left"], e["right"]) for e in problem["lines"] if e["left"] != e["right"]]
    need(all(x in fixed or y in fixed or any({x, y} <= b for b in bags) for x, y in edges),
         "missing edge")
    routes = {}
    for a, b in tree:
        for j, k in ((a, b), (b, a)):
            left = {j}
            for _ in ids:
                for u, v in tree:
                    if {u, v} != {a, b} and (u in left or v in left):
                        left.update((u, v))
            need(k not in left, "not a tree")
            area = set().union(*(bags[t] for t in left))
            across = set().union(*(bags[t] for t in ids-left))
            shared = bags[j] & bags[k]
            need(area & across == shared, "running intersection")
            variables = [x for x in sides if x in area or x in fixed]
            local = [(x, y) for x, y in edges if x in variables and y in variables and
                     (x in fixed or y in fixed or any({x, y} <= bags[t] for t in left))]
            routes[j, k] = {"vertices": variables, "edges": local, "facts": sorted(area),
                            "owned": [x for x in sides if x in area and home[x] in left],
                            "separator": [x for x in sides if x in shared], "cache": {}}
    return routes, home


def direct_table(problem, spec, extra):
    """Build a channel without reading other channels, aggregating actual local words."""
    pins = {x: extra[x] for x in spec["owned"] if x in extra}
    key = tuple(pins.items())
    if key not in spec["cache"]:
        sides = problem["sides"]
        table = {}
        for w in valid_words(spec["vertices"], spec["edges"], {**problem["anchors"], **pins}):
            row = tuple(w[v] for v in spec["separator"])
            mass, facts = table.setdefault(row, [0, set()])
            facts.update((x, w[x]) for x in spec["facts"])
            table[row][0] = mass+1
        spec["cache"][key] = [[list(r), m, sum(1 << (4*sides.index(x)+a-1) for x, a in f)]
                              for r, (m, f) in sorted(table.items())]
    return spec["cache"][key]


def project(record):
    """Extract only the global projection for equality against direct enumeration."""
    return {name:record[name] for name in ("count", "counts", "domains", "relations")}


def check_case(case, rec, limits, start):
    """Replay the full sequence, including replacement, rollback and no-op updates."""
    tag, raw_doc = case["label"], case["raw"]
    need(rec["label"] == tag and rec["plan"]["limits"] == limits, "plan binding")
    routes, home = channels(raw_doc, rec["plan"])
    stats, old, tables, last = Counter(), None, {}, None
    for i, (pins, obs) in enumerate(zip(questions(raw_doc), rec["answers"], strict=True)):
        if i % 64 == 0:
            need(monotonic()-start < 900, "incomplete check")
        expected = truth(raw_doc, pins)
        need(project(obs) == expected, f"projection mismatch {tag} {i}")
        stats["questions"] += 1
        stats["supported" if expected["count"] else "unsupported"] += 1
        stats["words"] += expected["count"]
        stats["ordered_masks"] += len(raw_doc["sides"])**2
        stats["color_counts"] += 4*len(raw_doc["sides"])
        if last == 0 and expected["count"]:
            stats["recoveries"] += 1
        if old is None:
            dirty = set(range(len(rec["plan"]["bags"])))
        else:
            dirty = {j for x, j in home.items() if old.get(x) != pins.get(x)}
            stats["retractions"] += int(bool(old.keys()-pins.keys()))
            stats["replacements"] += int(any(old[x] != pins[x] for x in pins.keys() & old.keys()))
            stats["repeats"] += int(old == pins)
        changes = {}
        for edge, spec in routes.items():
            before, after = tables.get(edge), direct_table(raw_doc, spec, pins)
            stats["directed_tables"] += 1
            stats["channel_rows"] += len(after)
            if before != after:
                if before is not None and [r[:2] for r in before] == [r[:2] for r in after]:
                    stats["changed_support_same_mass"] += 1
                changes[edge] = after
                tables[edge] = after
        delta = obs["delta"]
        need(delta["messages"] == [[j, k, changes[j,k]] for j, k in sorted(changes)],
             f"changed table mismatch {tag} {i}")
        expected_refresh = dirty | {k for _, k in changes}
        need(delta["dirty"] == sorted(dirty) and delta["refreshed"] == sorted(expected_refresh),
             f"dirty bags {tag} {i}")
        rebuild = sorted((j, k) for j, k in routes if j in dirty or
                         any(h != k and dest == j for h, dest in changes))
        need(sorted(tuple(pair) for pair in delta["rebuilt"]) == rebuild, f"rebuild {tag} {i}")
        stats["rebuilt"] += len(rebuild)
        stats["changed"] += len(changes)
        old, last = pins, expected["count"]
    stats["distinct_premises"] = stats["questions"]-2
    return dict(stats)


def verify(plan, data, start):
    """Keep malformed-input controls separate from legal zero-support cases."""
    need("scripts.joint_guard" not in sys.modules, "checker imported producer")
    need(data["version"] == "joint-guard-v1" and not data["oracle_feedback"], "producer version")
    output = {"simple": Counter(), "control": Counter()}
    rows = []
    for c, rec in zip(plan["cases"], data["cases"], strict=True):
        summary = check_case(c, rec, plan["limits"], start)
        output[c["kind"]].update(summary)
        output[c["kind"]]["graphs"] += 1
        rows.append({"label": c["label"], **summary})
    simple = output["simple"]
    need(simple["graphs"] == 76 and simple["distinct_premises"] == 41056, "coverage")
    need(len(data["bad_documents"]) == len(plan["malformed"]) and all(data["bad_documents"]),
         "invalid document accepted")
    test = plan["pin_test"]
    support = truth(test["raw"], test["valid"])
    need(project(data["pin_start"]) == support, "control seed")
    for item, _ in zip(data["bad_pins"], test["invalid"], strict=True):
        need(item["error"] and project(item["after"]) == support and
             item["after"]["delta"] == dict(dirty=[], rebuilt=[], refreshed=[], messages=[]),
             "invalid pin accepted or state changed")
    return {"summary": output, "cases": rows, "bad_documents_rejected": len(data["bad_documents"]),
            "bad_pins_rejected": len(data["bad_pins"]), "pin_control_checks": 1+len(data["bad_pins"])}


def main():
    """Require an input plan and all producer hashes before independent verification."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--stem", type=Path, default=STEM)
    args = parser.parse_args()
    start = monotonic()
    planfile, prod, seal, report = [args.stem.with_suffix(s) for s in
                                    (".plan.json.gz", ".producer.json.gz", ".index.json", ".check.json")]
    plan = manifest()
    if args.stage == "prepare":
        need(monotonic()-start < 900, "plan incomplete")
        save(planfile, plan)
        print(ref(planfile))
        return
    need(canonical(read(planfile)) == canonical(plan), "inventory changed")
    if args.stage == "produce":
        result = produce(plan, start)
        save(prod, result)
        need(monotonic()-start < 900, "incomplete producer")
        info = {"plan": ref(planfile), "producer": ref(prod), "seconds": monotonic()-start}
        save(seal, info)
        print(info)
        return
    info = read(seal)
    need(ref(planfile) == info["plan"] and ref(prod) == info["producer"], "archive changed")
    verdict = verify(plan, read(prod), start)
    need(monotonic()-start < 900, "check incomplete")
    verdict.update(status="passed", seal=ref(seal), seconds=monotonic()-start, producer_seconds=info["seconds"])
    save(report, verdict)
    print({k:v for k, v in verdict.items() if k != "cases"})
    print(ref(report))


if __name__ == "__main__":
    main()
