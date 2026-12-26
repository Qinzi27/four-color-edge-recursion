"""Predeclared exhaustive triple census for the anchored step-30 contact graph.

Production never queries an oracle. Only the check phase enumerates full
words, using the original separator lines before edge deduplication.
"""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.coverage_engine import reduce_width
from scripts.check_elimination_certificate import check

STAMP = "2026-12-23"
BASE = ROOT / "outputs" / ("icosahedral-census-" + STAMP)
UPSTREAM = ROOT / "outputs" / ("coverage-barrier-" + STAMP)
DOC = ROOT / "docs" / ("ICOSAHEDRAL_CENSUS_PROTOCOL-" + STAMP + ".md")
GEOMETRY = UPSTREAM.with_suffix(".geometry.json.gz")
PLAN = BASE.with_suffix(".plan.json")
ARCHIVE = BASE.with_suffix(".producer.jsonl.gz")
SEAL = BASE.with_suffix(".index.json")
REPORT = BASE.with_suffix(".check.json")
SIDES = ["S" + str(i) for i in range(13)]
FREE = range(2, 13)
K = (1, 2, 3, 4)
TARGET = ((2, 1), (10, 2), (12, 1))


def require(ok, message):
    """Keep all checks enabled with python -O."""
    if not ok:
        raise ValueError(message)


def encode(obj):
    """Canonical compact UTF-8 payloads for hashing and storage."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def save(path, obj):
    """Publish one new record without replacing a previous experiment."""
    with path.open("xb") as out:
        out.write(encode(obj) + b"\n")


def digest(path):
    """Hash a file in chunks, including the compressed certificate stream."""
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def inputs():
    """Bind the census to the exact stroke, ordered site sets and all imports."""
    geo = json.loads(gzip.decompress(GEOMETRY.read_bytes()))
    upstream = UPSTREAM.with_suffix(".plan.json")
    require(geo["status"] == "passed" and not geo["coloring_performed"]
            and digest(upstream) == geo["plan"]["sha256"], "geometry source")
    step = geo["prefixes"][-1]
    raw = step["raw"]
    require(step["strokes"] == 30 and step["audit"]["passed"]
            and raw["sides"] == SIDES and raw["anchors"] == {"S0": 1, "S1": 2}
            and not raw["states"] and not raw["point_contacts"], "input")
    lines = raw["lines"]
    require(all(line["kind"] == "separator" and line["left"] != line["right"]
                for line in lines), "expected only true separators")
    edges = sorted({tuple(sorted((SIDES.index(line["left"]), SIDES.index(line["right"]))))
                    for line in lines})
    data = dict(sides=SIDES, anchors=raw["anchors"],
                edges=[[SIDES[i], SIDES[j]] for i, j in edges])
    paths = {DOC, GEOMETRY, upstream, Path(__file__).resolve()}
    for module in tuple(sys.modules.values()):
        name = getattr(module, "__file__", None)
        if name and name.endswith(".py") and Path(name).resolve().is_relative_to(ROOT):
            paths.add(Path(name).resolve())
    manifest = dict(sources={p.relative_to(ROOT).as_posix(): digest(p) for p in paths},
                    seed=None, strokes=30, data=data, mapping=geo["final"]["mapping"],
                    raw_sha256=sha256(encode(raw)).hexdigest(), target=TARGET,
                    triples=list(combinations(FREE, 3)), words=list(product(K, repeat=3)),
                    max_cut=3, state_limit=50000, subset_limit=4096, width_limit=3,
                    phase_seconds=450, dfs_limit=6000000)
    return manifest, raw


def produce(plan, start):
    """Write all cutset proofs before computing any independent solution."""
    statuses = Counter()
    with ARCHIVE.open("xb") as f, gzip.GzipFile(
            filename="", fileobj=f, mode="wb", mtime=0, compresslevel=2) as out:
        for sites in plan["triples"]:
            for colors in plan["words"]:
                require(monotonic() - start < plan["phase_seconds"], "producer timeout")
                extra = {SIDES[i]: c for i, c in zip(sites, colors)}
                result = reduce_width(plan["data"], extra)
                statuses[result["status"]] += 1
                out.write(encode([sites, colors, result]) + b"\n")
    seal = dict(plan=digest(PLAN), archive=digest(ARCHIVE), bytes=ARCHIVE.stat().st_size,
                statuses=statuses, seconds=monotonic()-start)
    save(SEAL, seal)
    print(seal)


def enumerate_raw(raw, limit):
    """List all words using raw separators, duplicates included, and anchors."""
    earlier = [[] for _ in SIDES]
    for line in raw["lines"]:
        a, b = sorted([SIDES.index(line["left"]), SIDES.index(line["right"])])
        earlier[b].append(a)
    answer, visits = [], 0

    def visit(word):
        """Prune a prefix only upon encountering a monochromatic real edge."""
        nonlocal visits
        visits += 1
        require(visits <= limit, "DFS cap exceeded")
        i = len(word)
        if i == len(SIDES):
            answer.append(word)
            return
        choices = (raw["anchors"][SIDES[i]],) if SIDES[i] in raw["anchors"] else K
        for c in choices:
            if all(word[j] != c for j in earlier[i]):
                visit(word + (c,))

    visit(())
    return answer, visits


def replay(data, extra, result, matches):
    """Audit every structural probe, then the complete branch decomposition."""
    sides, edges = data["sides"], data["edges"]
    base = {**data["anchors"], **extra}
    free = [x for x in sides if x not in base]
    probes = [p for k in range(4) for p in combinations(free, k)]
    require((result["max_cut"], result["subset_limit"], result["state_limit"])
            == (3, 4096, 50000), "width engine limits")

    def verify(cut, word, record):
        """Independently replay the supplied elimination data on true edges."""
        pins = {**base, **dict(zip(cut, word))}
        require(record["width_limit"] == 3 and record["state_limit"] == 50000
                and check(sides, edges, pins, record), "bad certificate")

    n = len(result["failed"])
    require(n <= len(probes), "probe count")
    for cut, record in zip(probes, result["failed"]):
        require(record["status"] == "uncovered", "invalid failed probe")
        verify(cut, [1]*len(cut), record)
    status = result["status"]
    if status in ("unknown", "uncovered"):
        require(result["count"] is None and result["witness"] is None, "spurious conclusion")
        if status == "uncovered":
            require(n == len(probes) and not result["branches"], "unexamined cutset")
        return
    cut = probes[n]
    require(list(cut) == result["cut"] and len(result["branches"]) == 4**len(cut), "cut")
    total, witness = 0, None
    for word, record in zip(product(K, repeat=len(cut)), result["branches"]):
        verify(cut, word, record)
        require(record["status"] in ("sat", "unsat"), "incomplete branch")
        total += record["count"]
        witness = witness or record["witness"]
    require(total == result["count"] == len(matches) and witness == result["witness"]
            and status == ("sat" if total else "unsat"), "joint result")
    if total:
        require(tuple(witness[x] for x in sides) in matches, "witness outside raw solution set")


def actions(plan, solutions):
    """Construct D5 and the restricted color action, checking both on raw data."""
    index = {key: SIDES.index(name) for key, name in plan["mapping"].items()}
    require((index["p_r"], index["r"], index["h"]) == (0, 1, 12), "pole labels")
    u, v = [[index[p + str(i)] for i in range(5)] for p in ("U", "V")]
    pairs = {frozenset((0, 1))}
    for i in range(5):
        pairs.update(map(frozenset, [(1, u[i]), (12, v[i]), (u[i], u[i-1]),
                                     (v[i], v[i-1]), (u[i], v[i]), (u[i], v[i-1])]))
    require(len(pairs) == 31 and pairs == {frozenset(map(SIDES.index, edge))
                                            for edge in plan["data"]["edges"]}, "raw graph")
    spatial = []
    for s, b in product((1, -1), range(5)):
        g = list(range(13))
        for i in range(5):
            g[u[i]] = u[(s*i+b) % 5]
            g[v[i]] = v[(s*i+b+(s-1)//2) % 5]
        require({frozenset(g[i] for i in e) for e in pairs} == pairs, "edge action")
        spatial.append(tuple(g))
    require(len(set(spatial)) == 10, "D5 order")
    colors = [(0, a, 2, b, c) for a, b, c in permutations((1, 3, 4))]
    group = list(product(spatial, colors))
    for g, perm in group:
        transformed = set()
        for w in solutions:
            t = list(w)
            for i in FREE:
                t[g[i]] = perm[w[i]]
            transformed.add(tuple(t))
        require(transformed == set(solutions), "invalid solution action")
    return dict(D5=list(product(spatial, colors[:1])),
                S3=list(product(spatial[:1], colors)), D5xS3=group)


def quotient(gaps, group):
    """Partition labelled failures and keep the complete orbit of the test case."""
    seen, rows, target = set(), [], None
    for key in sorted(gaps):
        if key in seen:
            continue
        orbit = {tuple(sorted((g[i], p[c]) for i, c in key)) for g, p in group}
        require(min(orbit) == key and not seen & orbit and orbit <= gaps.keys()
                and len(group) % len(orbit) == 0, "orbit")
        seen.update(orbit)
        row = dict(representative=key, size=len(orbit), stabilizer=len(group)//len(orbit))
        rows.append(row)
        if TARGET in orbit:
            target = {**row, "members": sorted(orbit)}
    require(len(seen) == len(gaps), "incomplete orbit partition")
    return dict(number=len(rows), sizes=Counter(x["size"] for x in rows), rows=rows, target=target)


def audit(plan, raw, start):
    """Compare every record with exact projections of the complete raw solutions."""
    seal = json.loads(SEAL.read_bytes())
    require(seal["archive"] == digest(ARCHIVE) and seal["plan"] == digest(PLAN), "seal")
    full, visits = enumerate_raw(raw, plan["dfs_limit"])
    require(full, "anchors already impossible")
    groups = actions(plan, full)
    classes, cuts, statuses, gaps = Counter(), Counter(), Counter(), {}
    conflicts = 0
    with gzip.open(ARCHIVE, "rb") as stream:
        for sites in plan["triples"]:
            for colors in plan["words"]:
                require(monotonic() - start < plan["phase_seconds"], "checker timeout")
                a, b, record = json.loads(next(stream))
                require((tuple(a), tuple(b)) == (sites, colors), "query order")
                key = tuple(zip(sites, colors))
                extra = {SIDES[i]: c for i, c in key}
                pins = {**raw["anchors"], **extra}
                direct = any(x in pins and y in pins and pins[x] == pins[y]
                             for x, y in plan["data"]["edges"])
                conflicts += direct
                supports = [{j for j, w in enumerate(full) if w[i] == c} for i, c in key]
                matches = [full[j] for j in set.intersection(*supports)]
                replay(plan["data"], extra, record, matches)
                statuses[record["status"]] += 1
                if record["cut"] is not None:
                    cuts[len(record["cut"])] += 1
                pairs = [x & y for x, y in combinations(supports, 2)]
                if matches:
                    classes["extendible"] += 1
                elif not all(supports):
                    classes["singleton_failure"] += 1
                elif not all(pairs):
                    classes["pair_failure"] += 1
                else:
                    classes["joint_only"] += 1
                    gaps[key] = [min(t) for t in pairs]
                require(not direct or (not matches and not all(pairs)), "pin conflict")
        require(stream.read() == b"" and sum(classes.values()) == 10560
                and statuses == seal["statuses"], "completeness")
    orbits = {name: quotient(gaps, group) for name, group in groups.items()}
    summary = dict(classes=classes, direct_conflicts=conflicts, producer=statuses,
                   unknown=statuses["unknown"], uncovered=statuses["uncovered"],
                   online_reachability_unchecked=10560, cut_sizes=cuts,
                   raw_solution_count=len(full), visits=visits, sides=SIDES,
                   joint_only_site_sets=len({tuple(i for i, c in k) for k in gaps}),
                   seconds=monotonic()-start)
    save(REPORT, dict(summary=summary, plan=digest(PLAN), seal=digest(SEAL),
                      solutions=full, orbits=orbits,
                      gap_format="numeric site/color pairs, then zero-based solution indices for pairs 01,02,12",
                      gaps=sorted(gaps.items())))
    print(summary)
    for name, part in orbits.items():
        t = part["target"]
        print(name, part["number"], part["sizes"], t and (t["representative"], t["size"]))


def main():
    """Require a matching frozen input manifest on every subsequent invocation."""
    start = monotonic()
    plan, raw = inputs()
    phase, = sys.argv[1:]
    if phase == "prepare":
        save(PLAN, plan)
        print("manifest", digest(PLAN))
        return
    require(PLAN.read_bytes() == encode(plan) + b"\n", "input drift")
    if phase == "produce":
        produce(plan, start)
    elif phase == "check":
        audit(plan, raw, start)
    else:
        raise ValueError("expected prepare, produce or check")


if __name__ == "__main__":
    main()
