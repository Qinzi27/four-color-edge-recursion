"""Freeze, predict and independently audit bounded-arity rim interfaces.

The producer uses only the analytic compression rule and arc propagation.
The offline checker gets the answer by literal assignments and set cover.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import combinations, product
import json
from operator import itemgetter
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.rim_projection import RimProjection

STEM = ROOT / "outputs/rim-scopes-2026-12-23"
CAPS = (3, 4, 5)
K = [1, 2, 3, 4]


def encode(value):
    """Canonical bytes for all JSON bindings."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def ref(p):
    """Expose only a repository-relative path and a content digest."""
    return {"path": p.resolve().relative_to(ROOT).as_posix(), "sha256": sha256(p.read_bytes()).hexdigest()}


def save(p, value):
    """Exclusive creation with deterministic gzip when requested."""
    data = encode(value)
    with p.open("xb") as f:
        f.write(gzip.compress(data, compresslevel=4, mtime=0) if p.suffix == ".gz" else data)


def read(p):
    """Read the sealed canonical payload."""
    data = p.read_bytes()
    return json.loads(gzip.decompress(data) if p.suffix == ".gz" else data)


def require(condition, message):
    """Check conditions even when Python is run with -O."""
    if not condition:
        raise ValueError(message)


def plan():
    """Materialize all profiles without computing a solution."""
    profiles = []

    def add(t, family, hub, rim):
        """Store lists before removing the anchored color on the rim."""
        data = {"n": len(rim), "t": t, "family": family, "lists": [hub, *rim]}
        profiles.append(dict(data, sha256=sha256(encode(data)).hexdigest()))

    for n in range(3, 9):
        for family, hub in (("free", K), ("same", [2]), ("different", [1, 3, 4])):
            add(2, family, hub, [K]*n)
    for n in (4, 6, 8):
        for rim in product(([3, 4], [1, 3, 4]), repeat=n):
            add(2, "switch", [1, 2], rim)
    for n in range(3, 9):
        for family, first in (("single", [1]), ("empty", [])):
            add(4, family, K, [first]+[K]*(n-1))
    for rim in product(([2, 4], [2, 3, 4]), repeat=6):
        add(1, "other", [1, 3, 4], rim)
    require(len(profiles) == 430, "incomplete profiles")
    return {"version": "rim-interface-v1", "seed": None, "profiles": profiles, "caps": list(CAPS),
            "sources": [ref(Path(__file__)), ref(ROOT / "scripts/rim_projection.py"),
                        ref(ROOT / "docs/RIM_SCOPE_PROTOCOL-2026-12-23.md")],
            "soft_seconds": 600, "max_raw_words": 4**9}


def predict(profile):
    """Freeze exact-pair masks and the proposed extra scopes for every observed set."""
    model = RimProjection(profile["lists"], profile["t"])
    rows = []
    for mask in range(1 << (profile["n"]+1)):
        sites = [i for i in range(profile["n"]+1) if mask & (1 << i)]
        plans = [model.certificate(sites, k) for k in CAPS]
        rows.append([plans[0]["predicted_extra"], *[p["scopes"] for p in plans]])
    return {"profile": profile["sha256"], "pairs": model.pairs, "active": model.active, "rows": rows}


@lru_cache(maxsize=24)
def raw_words(n, t):
    """Literal edge test. Do not import or reuse any transfer or parity computation."""
    rim = tuple(range(1, n+1))
    edges = list(zip(rim, rim[1:]+rim[:1])) + [(0, i) for i in rim]
    return [w for w in product(K, repeat=n+1) if all(w[i] != t for i in rim)
            and all(w[i] != w[j] for i, j in edges)]


def exact_masks(words, size):
    """Form every ordered color-pair projection, including self-pairs."""
    return [[sum(2**((a-1)*4+b-1) for a, b in {(w[i], w[j]) for w in words})
             for j in range(size)] for i in range(size)]


def minimum_by_cover(true, extra, width):
    """Find the fewest direct extra constraints by covering all false tuples.

    For each candidate take the strongest permissible constraint, the exact
    projection. No constraint on those sites can exclude additional tuples.
    """
    if not extra:
        return [0]*len(CAPS)
    full = (1 << len(extra))-1
    options = set()
    minima = []
    for k in CAPS:
        for coords in combinations(range(width), k):
            take = itemgetter(*coords)
            legal = {take(w) for w in true}
            reject = sum(1 << j for j, w in enumerate(extra) if take(w) not in legal)
            if reject:
                options.add(reject)

        @lru_cache(None)
        def cover(left):
            """Branch over all masks rejecting the least remaining false row."""
            if left == 0:
                return 0
            first = left & -left
            return 1 + min((cover(left & ~r) for r in options if r & first), default=999)

        minima.append(cover(full))
    return minima


def audit(profile, saved, index, report):
    """Compare the complete pair relaxation, every filtered join and the true minimum."""
    n, t = profile["n"], profile["t"]
    lists = profile["lists"]
    require(saved["profile"] == profile["sha256"], "input order")
    size = n+1
    words = [w for w in raw_words(n, t) if all(c in allowed for c, allowed in zip(w, lists))]
    require(saved["pairs"] == exact_masks(words, size), "pair discrepancy")
    model = RimProjection(lists, t)
    require(model.pairs == saved["pairs"] and model.active == saved["active"], "changed pair procedure")
    require(len(saved["rows"]) == 1 << size, "subset coverage")
    total = Counter()
    stream = sha256()
    for mask, row in enumerate(saved["rows"]):
        sites = [i for i in range(size) if mask & (1 << i)]
        truth = {tuple(w[i] for i in sites) for w in words}
        joined = set(model.pair_join(sites))
        require(truth <= joined, "true tuple missing from pair join")
        extra = sorted(joined-truth)
        require(row[0] == len(extra), "incorrect false tuple prediction")
        # Pair masks were compared to exact projections. Independently count
        # possible join rows using a Cartesian scan of the supported domains.
        domain = [sorted({w[i] for w in words}) for i in sites]
        checks = [(a, b, {(w[i], w[j]) for w in words}) for a, i in enumerate(sites)
                  for b, j in enumerate(sites) if a < b]
        direct = {u for u in product(*domain) if all((u[a], u[b]) in r for a, b, r in checks)} if words else set()
        require(joined == direct, "pair join mismatch")
        optimal = minimum_by_cover(truth, extra, len(sites))
        require(len(row) == 4, "arity coverage")
        for k, scopes, optimum in zip(CAPS, row[1:], optimal):
            require(len(scopes) == optimum and all(3 <= len(s) <= k and len(set(s)) == len(s)
                    and set(s) <= set(sites) for s in scopes), "not optimal or illegal scope")
            if scopes:
                filtered = {w for w in joined if all(model.check_scope(s, dict(zip(sites, w)))
                                                    for s in scopes)}
            else:
                filtered = joined
            require(filtered == truth, "repair changed true relation")
            total["cost_"+str(k)] += optimum
        total.update(interfaces=1, true_rows=len(truth), joined_rows=len(joined),
                     gap_interfaces=int(bool(extra)), extra_rows=len(extra))
        stream.update(encode([mask, sorted(truth), extra, optimal])+b"\n")
        if profile["family"] == "free" and n % 2 == 0 and sites == [0, *range(1, n+1, 2)]:
            report["examples"].append({"n": n, "sites": sites, "true": len(truth),
                                       "join": len(joined), "excess": len(extra), "minimum": optimal,
                                       "scopes": row[1:], "first_extra": list(extra[0])})
    return {"id": index, "words": len(words), "counts": dict(total), "stream": stream.hexdigest()}


def main():
    """Execute a single stage, storing no successful status on interrupted evidence."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce", "check"))
    parser.add_argument("--stem", type=Path, default=STEM)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    stem = args.stem.resolve()
    manifest, archive, result = [stem.with_name(stem.name+"."+s) for s in
                                 ("plan.json", "archive.json.gz", "check.json")]
    if args.stage == "prepare":
        save(manifest, plan())
        print(ref(manifest))
        return 0
    frozen = read(manifest)
    require(frozen == plan(), "source or input drift")
    checking = args.stage == "check"
    target = (args.output or result) if checking else archive
    require(not target.exists(), "use a new output name")
    start = monotonic()
    report = {"plan": ref(manifest), "status": "pending", "profiles": []}
    try:
        if checking:
            seal = read(archive)
            require(seal["plan"] == report["plan"] and seal["status"] == "sealed" and
                    len(seal["profiles"]) == 430, "producer incomplete")
            report.update(archive=ref(archive), examples=[], raw_feedback=False)
        counts = Counter()
        for i, profile in enumerate(frozen["profiles"]):
            if checking:
                item = audit(profile, seal["profiles"][i], i, report)
                counts.update(item["counts"])
            else:
                item = predict(profile)
            report["profiles"].append(item)
            if monotonic()-start > frozen["soft_seconds"]:
                raise TimeoutError("deadline")
            if i % 100 == 0:
                print(args.stage, i, flush=True)
        if checking:
            require(ref(archive) == report["archive"], "archive changed")
            report.update(totals=dict(counts), status="passed")
        else:
            report.update(status="sealed")
    except (TimeoutError, MemoryError) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except ValueError as exc:
        report.update(status="disagreement", reason=str(exc), profile=len(report["profiles"]))
    report["seconds"] = monotonic()-start
    save(target, report)
    require(read(target) == report, "readback")
    print(report["status"], report.get("reason"), report.get("totals"), ref(target))
    return int(report["status"] not in ("passed", "sealed"))


if __name__ == "__main__":
    raise SystemExit(main())
