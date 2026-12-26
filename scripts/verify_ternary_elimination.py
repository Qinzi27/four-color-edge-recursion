"""Independent static audit of residual width, exact tables and reconstruction."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
STEM = ROOT / "outputs/ternary-elimination-2026-12-23"
K = (1, 2, 3, 4)


def require(ok, reason):
    """Report a controlled mismatch even with assertions disabled."""
    if not ok:
        raise ValueError(reason)


def encode(d):
    """Canonical bytes for JSON bindings."""
    return json.dumps(d, sort_keys=True, separators=(",", ":")).encode()


def ref(p):
    """Do not record local machine paths."""
    return {"path": p.relative_to(ROOT).as_posix(), "sha256": sha256(p.read_bytes()).hexdigest()}


def write(p, d):
    """Create only a new artifact."""
    data = encode(d)
    with p.open("xb") as f:
        f.write(gzip.compress(data, mtime=0) if p.suffix == ".gz" else data)


def read(p):
    """Read an earlier stage and preserve the JSON representation."""
    data = p.read_bytes()
    return json.loads(gzip.decompress(data) if p.suffix == ".gz" else data)


def plan():
    """Fully materialize labelled inputs before invoking any algorithm."""
    paths = [Path(__file__).resolve(), ROOT / "scripts/ternary_elimination.py",
             ROOT / "docs/TERNARY_ELIMINATION_PROTOCOL-2026-12-23.md"]
    rows = []

    def add(tag, word, edges, pins, width, budget=50000):
        """Preserve the specified tie order of the vertices."""
        row = dict(sides=list(word), edges=[list(e) for e in edges], pins=pins,
                   width=width, state_limit=budget)
        rows.append({"tag": tag, "input": row, "sha256": sha256(encode(row)).hexdigest()})

    for n in range(6):
        word = "abcde"[:n]
        universe = list(combinations(word, 2))
        for bits in range(1 << len(universe)):
            edges = [e for i, e in enumerate(universe) if bits & (1 << i)]
            for k in (2, 3):
                add("all-"+str(k), word, edges, {}, k)
    for colors in product(range(5), repeat=4):
        add("K4-pins", "abcd", combinations("abcd", 2),
            {v: a for v, a in zip("abcd", colors) if a}, 3)
    octa = [[i, j] for left, right in combinations(("aA", "bB", "cC"), 2)
            for i, j in product(left, right)]
    trap = [e for e in octa if not all(x.islower() for x in e)] + [["x", v] for v in "abc"]
    for k in (2, 3):
        add("trap", "xabcABC", trap, {}, k)
    for k in (3, 4):
        add("oct", "abcABC", octa, {}, k)
    for word in ("abcdef", "abcdefg"):
        add("clique", word, combinations(word, 2), {}, len(word)-1)
    add("budget", "xabcABC", trap, {}, 3, 1)
    require(len(rows) == 2832, "plan size")
    return {"sources": [ref(p) for p in paths], "cases": rows, "soft_seconds": 240,
            "seed": None, "version": "separator-audit-v1"}


def audit(row, result, summary):
    """Compare each saved result with literal colors and set-based graph operations."""
    spec, tag = row["input"], row["tag"]
    sides, pins, width = spec["sides"], spec["pins"], spec["width"]
    edges = {frozenset(e) for e in spec["edges"]}
    free = [x for x in sides if x not in pins]
    rank = {x: i for i, x in enumerate(sides)}
    status = result["status"]
    require(result["pins"] == pins and result["sides"] == sides and result["width_limit"] == width
            and result["state_limit"] == spec["state_limit"] and result["states"] <= spec["state_limit"]
            and edges == {frozenset(e) for e in result["raw_edges"]}, "input binding")
    initial = {x: {y for y in free if frozenset((x, y)) in edges} for x in free}
    lists = {x: [a for a in K if not any(a == b and frozenset((x, y)) in edges
                                        for y, b in pins.items())] for x in free}
    conflicts = [[a, b] for a, b in combinations(sides, 2) if a in pins and b in pins
                 and pins[a] == pins[b] and frozenset((a, b)) in edges]
    require(result["lists"] == lists and result["pin_conflicts"] == conflicts, "anchored lists")
    require(result["residual_mask"] == sum(1 << rank[x] for x in free), "residual mask")
    if tag == "budget":
        require(status == "unknown" and result["reason"] == "TimeoutError" and
                result["count"] is None and result["witness"] is None, "cutoff")
        return {"status": status, "cutoff_only": True}

    def replay(seq, bound):
        """Make the ordering test independent of the producer's bitset implementation."""
        graph = {v: set(neighbors) for v, neighbors in initial.items()}
        bags = []
        for x in seq:
            ns = graph.pop(x)
            if len(ns) > bound:
                return None
            ordered = sorted(ns, key=rank.get)
            fill = [[i, j] for i, j in combinations(ordered, 2) if j not in graph[i]]
            for i, j in fill:
                graph[i].add(j)
                graph[j].add(i)
            for y in ns:
                graph[y].remove(x)
            bags.append((ordered, fill))
        return bags, graph

    # Every failure-mask successor must already have been certified.
    seen = set()
    for m in result["failed_masks"]:
        require(m and m not in seen and m & ~result["residual_mask"] == 0, "failure mask")
        blocked = [x for x in free if not m & (1 << rank[x])]
        g = replay(blocked, len(sides))[1]
        require(all((m ^ (1 << rank[x])) in seen for x in g if len(g[x]) <= width),
                "failure sub-DAG gap")
        seen.add(m)
    feasible = any(replay(order, width) is not None for order in permutations(free))
    raw_count = 0
    for word in product(K, repeat=len(free)):
        values = dict(pins, **dict(zip(free, word)))
        raw_count += all(values[a] != values[b] for a, b in spec["edges"])
    summary["raw_words"] += 4**len(free)
    out = {"status": status, "true_count": raw_count, "covered": feasible}
    if not feasible:
        require(status == "uncovered" and result["residual_mask"] in seen
                and result["witness"] is None and result["count"] is None, "false coverage")
        return out
    require(status == ("sat" if raw_count else "unsat") and result["count"] == raw_count,
            "solution count")
    w = result["witness"]
    if raw_count:
        require(set(w) == set(sides) and all(a in K for a in w.values())
                and all(w[x] == a for x, a in pins.items())
                and all(w[x] != w[y] for x, y in spec["edges"]), "bad witness")
    else:
        require(w is None, "false witness")
    order = result["order"]
    require(sorted(order) == sorted(free) and len(result["tables"]) == len(order), "order")
    played = replay(order, width)
    require(played is not None and result["width"] == max((len(s) for s, _ in played[0]), default=0),
            "wrong width")
    children = defaultdict(list)
    desc = {}
    for x, table, (sep, fill) in zip(order, result["tables"], played[0]):
        parent = min(sep, key=order.index) if sep else None
        children[parent].append(x)
        require(table["parent"] == parent and table["children"] == children[x]
                and table["pivot"] == x and table["separator"] == sep and table["fill_added"] == fill
                and table["true_neighbors"] == [y for y in sep if y in initial[x]], "bag metadata")
        desc[x] = [x] + [u for v in children[x] for u in desc[v]]
        interior = desc[x]
        active = [(a, b) for a, b in spec["edges"] if a not in pins and b not in pins
                  and (a in interior or b in interior)]
        require(all({a, b} <= set(interior+sep) for a, b in active), "lost separator")
        counts = defaultdict(lambda: [0]*4)
        # No child tables or counts are reused in this independent audit.
        for values in product(K, repeat=len(interior)+len(sep)):
            assignment = dict(zip(sep+interior, values))
            if (all(assignment[v] in lists[v] for v in interior)
                    and all(assignment[a] != assignment[b] for a, b in active)):
                counts[values[:len(sep)]][assignment[x]-1] += 1
        require(table["rows"] == [[list(key), val] for key, val in sorted(counts.items())],
                "incorrect conditional count")
        summary["tables"] += 1
        summary["cells"] += 4**(1+len(sep))
    if tag == "trap" and width == 3:
        first = min(initial, key=lambda v: (len(initial[v]), rank[v]))
        stuck = replay([first], width)[1]
        require(first == "x" and all(len(ns) == 4 for ns in stuck.values()) and
                replay("abcxABC", width) is not None and order[0] != "x", "bad greedy control")
        out.update(greedy_first=first, stuck_degrees=[len(ns) for ns in stuck.values()],
                   certified_order=order)
    return out


def main():
    """Require sealed records before checking and never overwrite prior evidence."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--stem", type=Path, default=STEM)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    stem = args.stem.resolve()
    manifest, archive, report = [stem.with_name(stem.name+"."+s)
                                 for s in ("plan.json.gz", "producer.json.gz", "check.json")]
    if args.stage == "prepare":
        write(manifest, plan())
        print(ref(manifest))
        return 0
    check = args.stage == "check"
    target = (args.output or report) if check else archive
    require(not target.exists(), "fresh path required")
    frozen = read(manifest)
    require(plan() == frozen, "input drift")
    start = monotonic()
    rows = frozen["cases"]
    data = {"plan": ref(manifest), "status": "incomplete", "rows": [], "oracle_feedback": False}
    try:
        if check:
            sealed = read(archive)
            require(sealed["status"] == "sealed" and sealed["plan"] == data["plan"]
                    and len(sealed["rows"]) == len(rows), "incomplete archive")
            data["producer"] = ref(archive)
            summary = Counter()
            tags = defaultdict(Counter)
        else:
            from scripts.ternary_elimination import analyze
        for i, row in enumerate(rows):
            if check:
                saved = sealed["rows"][i]
                require(row["sha256"] == saved["sha256"], "row hash")
                answer = audit(row, saved["result"], summary)
                tags[row["tag"]][answer["status"]] += 1
                data["rows"].append(answer)
            else:
                data["rows"].append({"sha256": row["sha256"], "result": analyze(**row["input"])})
            if monotonic()-start > frozen["soft_seconds"]:
                raise TimeoutError("deadline")
        if check:
            data.update(summary=dict(summary), tags={k: dict(v) for k, v in tags.items()},
                        status="passed", scope="Last row is an intentional unknown, never coverage.")
        else:
            data["status"] = "sealed"
    except (MemoryError, TimeoutError) as exc:
        data.update(status="unknown", reason=type(exc).__name__)
    except ValueError as exc:
        data.update(status="disagreement", issue=str(exc), row=len(data["rows"]))
    data["seconds"] = monotonic()-start
    write(target, data)
    require(read(target) == data, "readback")
    print(data["status"], len(data["rows"]), data.get("issue"), data.get("summary"),
          data.get("tags"), ref(target))
    return int(data["status"] not in ("passed", "sealed"))


if __name__ == "__main__":
    raise SystemExit(main())
