"""Test a list-only ternary gap formula on the anchored octahedron.

Prepare the finite input partition, archive predictions, then audit against
literal proper colorings. No production colorer, PC code or scheduler enters.
The comparison concerns exact binary marginals even if a narrower algorithm
is not able to compute them.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import prod
from pathlib import Path
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "outputs/triple-census-2026-12-23"
SOURCE = (Path(__file__).resolve(), ROOT / "docs/TRIPLE_CENSUS_PROTOCOL-2026-12-23.md",
          ROOT / "scripts/verify_octahedron_pins.py", ROOT / "outputs/octahedron-pins-2026-12-23.json")
NAMES = "habcd"
K = (1, 2, 3, 4)
Q = (1, 3, 4)
TRIPLES = ["".join(t) for t in combinations(NAMES, 3)]
LIMIT = 180


def encode(value):
    """Serialize lists and tuples identically for stream-hash replay."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def require(test, diagnosis):
    """Keep checks active under Python's optimization flag."""
    if not test:
        raise ValueError(diagnosis)


def fingerprint(file):
    """Bind raw file bytes with a repository-relative path."""
    return {"path": file.relative_to(ROOT).as_posix(), "sha256": sha256(file.read_bytes()).hexdigest()}


def inputs(groups):
    """Use one row per tuple of nonempty lists and retain all local source pins."""
    for selected in product(*(groups[x] for x in NAMES)):
        lists, members = zip(*selected)
        yield lists, prod(map(len, members)), members


def plan(deadline):
    """Construct the five independent local partitions without a solution oracle."""
    groups = {}
    for site in NAMES:
        local = defaultdict(list)
        for fixed, leaf in product(range(5), repeat=2):
            colors = set(K if site == "h" else Q)
            if fixed:
                colors.intersection_update((fixed,))
            colors.discard(leaf)
            if colors:
                local[tuple(sorted(colors))].append((fixed, leaf))
        groups[site] = sorted(local.items())
    digest, rows, mass = sha256(), 0, 0
    for lists, weight, _ in inputs(groups):
        deadline()
        digest.update(encode([lists, weight]) + b"\n")
        rows += 1
        mass += weight
    require(rows == 21609 and mass == 1753941, "input coverage")
    return {"groups": groups, "site_order": NAMES, "triples": TRIPLES, "parts": ["rh", "ac", "bd"],
            "leaves_on": "r"+NAMES, "anchors": {"r": 2, "p_r": 1}, "colors": K,
            "input_rows_sha256": digest.hexdigest(), "classes": rows, "pins": mass,
            "pin_count_including_local_conflicts": 5**10, "seed": None,
            "sources": [fingerprint(p) for p in SOURCE], "soft_seconds_per_stage": LIMIT}


def forecast(lists):
    """Predict unsupported triples solely from the five lists, before enumeration."""
    table = dict(zip(NAMES, lists))
    result = {name: [] for name in TRIPLES}
    for opposite, rest in (("ac", "bd"), ("bd", "ac")):
        for q, alpha, beta in permutations(Q):
            if ({2, q} <= set(table["h"])
                    and all({alpha, beta} <= set(table[x]) for x in opposite)
                    and all(set(Q) <= set(table[x]) for x in rest)):
                result["h"+opposite].append((q, alpha, beta))
    return result


def predict(frozen, output, deadline):
    """Persist every predicted nonempty difference and bind all predictions."""
    stream, nonempty = sha256(), {}
    for row, (lists, _, _) in enumerate(inputs(frozen["groups"])):
        deadline()
        table = forecast(lists)
        stream.update(encode([row, table])+b"\n")
        if any(table.values()):
            nonempty[str(row)] = {x: v for x, v in table.items() if v}
        output["processed"] += 1
    output.update(nonempty=nonempty, stream_sha256=stream.hexdigest())
    require(output["processed"] == frozen["classes"], "incomplete forecasts")


def direct_input(frozen):
    """Audit local leaf elimination, then enumerate the literal tripartite core."""
    legal = {}
    for x in NAMES:
        partition = {tuple(pin): tuple(lst) for lst, pins in frozen["groups"][x] for pin in pins}
        for c, p in product(range(5), repeat=2):
            parents = {a for a, b in product(K, repeat=2)
                       if a != b and (x == "h" or a != 2) and c in (0, a) and p in (0, b)}
            require(tuple(sorted(parents)) == partition.get((c, p), ()), "leaf partition mismatch")
            legal[x, c, p] = parents
    edges = [(x, y) for left, right in combinations(frozen["parts"], 2)
             for x in left for y in right]
    require(len(edges) == 12 and frozen["anchors"] == {"r": 2, "p_r": 1}, "bad raw graph")
    words = []
    for word in product(K, repeat=5):
        values = dict(zip(NAMES, word), r=2, p_r=1)
        if values["r"] != values["p_r"] and all(values[x] != values[y] for x, y in edges):
            words.append(word)
    require(len(words) == 24, "raw core census")
    return legal, words


def projections(words, indexes):
    """Build the three pair projections independently and join them explicitly."""
    i, j, k = indexes
    left = {(w[i], w[j]) for w in words}
    right = {(w[j], w[k]) for w in words}
    ends = {(w[i], w[k]) for w in words}
    join = {(a, b, c) for a, b in left for c in K if (b, c) in right and (a, c) in ends}
    true = {(w[i], w[j], w[k]) for w in words}
    return true, join


def example(row, members, words, indexes, gap):
    """Record raw representative, all possible core words and three pair witnesses."""
    bad = min(gap)
    witnesses = [next(w for w in words if w[indexes[i]] == bad[i] and w[indexes[j]] == bad[j])
                 for i, j in combinations(range(3), 2)]
    return {"row": row, "pins": [pins[0] for pins in members], "solutions": words,
            "gap": sorted(gap), "first_bad": bad, "witnesses_01_02_12": witnesses}


def audit(frozen, sealed, output, deadline):
    """Compare truth, joins, predeclared list predictions and a parity test."""
    legal, words = direct_input(frozen)
    ids = {name: tuple(NAMES.index(x) for x in name) for name in TRIPLES}
    total, metrics, first, baseline = Counter(), {x: Counter() for x in TRIPLES}, {}, {}
    stream, predictions = sha256(), sha256()
    output.update(total=total, interfaces=metrics, first=first, anchors_only=baseline,
                  raw_core_words=4**5, legal_core_words=len(words))
    for row, (lists, weight, members) in enumerate(inputs(frozen["groups"])):
        deadline()
        source = [pins[0] for pins in members]
        exact = [w for w in words if all(c in legal[x, pin[0], pin[1]] for x, c, pin in zip(NAMES, w, source))]
        total["classes"] += 1
        total["pins"] += weight
        if exact:
            total["sat_classes"] += 1
            total["sat_pins"] += weight
        tables, actual, overlaps = {}, {}, 0
        for name, indexes in ids.items():
            true, join = projections(exact, indexes)
            gap = join - true
            actual[name] = sorted(gap)
            tables[name] = [sorted(true), sorted(join)]
            # This is a diagnostic on exact marginals, never a producer stage.
            filtered = {(a, b, c) for a, b, c in join
                        if not (name in ("hac", "hbd") and a != 2 and b != c)}
            predicted = sealed["nonempty"].get(str(row), {}).get(name, [])
            if encode(sorted(gap)) != encode(predicted) or filtered != true:
                output["disagreement"] = {"row": row, "lists": lists, "source": source,
                                          "words": exact, "interface": name, "predicted": predicted,
                                          "tables": tables[name], "filtered": sorted(filtered)}
                raise ValueError("projection disagreement")
            stats = metrics[name]
            for label, values in (("truth", true), ("join", join), ("excess", gap)):
                stats[label] += len(values)
                stats[label+"_weighted"] += weight*len(values)
            stats["gap_classes"] += int(bool(gap))
            stats["gap_pins"] += weight*bool(gap)
            if gap:
                overlaps += 1
                total["excess"] += len(gap)
                total["excess_weighted"] += len(gap)*weight
                if name not in first:
                    first[name] = example(row, members, exact, indexes, gap)
                if not any(c or leaf for c, leaf in source):
                    baseline[name] = example(row, members, exact, indexes, gap)
        if overlaps:
            total["gap_classes"] += 1
            total["gap_pins"] += weight
        if overlaps > 1:
            total["overlap_classes"] += 1
            total["overlap_pins"] += weight
        predictions.update(encode([row, actual])+b"\n")
        stream.update(encode([row, lists, weight, exact, tables])+b"\n")
        output["processed"] += 1
    output.update(stream_sha256=stream.hexdigest(), tested_interfaces=output["processed"]*len(TRIPLES))
    require(predictions.hexdigest() == sealed["stream_sha256"], "prediction hash mismatch")
    require(len(sealed["nonempty"]) == total["gap_classes"], "unexpected prediction rows")
    require(total["classes"] == frozen["classes"] and total["pins"] == frozen["pins"], "input coverage")
    require((total["gap_classes"], total["gap_pins"], total["overlap_classes"], total["overlap_pins"],
             total["excess"], total["excess_weighted"]) == (58, 424, 4, 64, 144, 1296), "wrong totals")
    require(all((s["gap_classes"], s["gap_pins"]) == ((31, 244) if x in ("hac", "hbd") else (0, 0))
                for x, s in metrics.items()), "wrong per-interface counts")


def main():
    """Freeze input, produce list-only predictions or check a complete sealed batch."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "predict", "check"))
    parser.add_argument("--prefix", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output and args.stage != "check":
        parser.error("only check takes --output")
    stem = args.prefix.resolve()
    manifest = stem.with_suffix(".plan.json")
    prediction = stem.with_suffix(".prediction.json")
    target = {"prepare": manifest, "predict": prediction,
              "check": args.output or stem.with_suffix(".check.json")}[args.stage]
    if target.exists():
        parser.error("choose a fresh output")
    started = monotonic()

    def deadline():
        """A soft time overrun is an unknown, never an empty solution set."""
        if monotonic()-started > LIMIT:
            raise TimeoutError

    result = {"processed": 0, "stage": args.stage}
    try:
        frozen = plan(deadline)
        if args.stage == "prepare":
            result = frozen
        else:
            require(encode(frozen) == encode(json.loads(manifest.read_bytes())), "manifest drift")
            result["plan"] = fingerprint(manifest)
            if args.stage == "predict":
                predict(frozen, result, deadline)
                result["status"] = "sealed"
            else:
                result["prediction"] = fingerprint(prediction)
                sealed = json.loads(prediction.read_bytes())
                require(sealed["status"] == "sealed" and sealed["plan"] == result["plan"]
                        and sealed["processed"] == frozen["classes"], "incomplete prediction")
                audit(frozen, sealed, result, deadline)
                result["status"] = "passed"
        deadline()
    except (MemoryError, TimeoutError, ValueError) as exc:
        result.update(status="disagreement" if isinstance(exc, ValueError) else "unknown",
                      reason=type(exc).__name__+" "+str(exc))
    with target.open("x", encoding="utf-8", newline="\n") as out:
        print(json.dumps(result, sort_keys=True, indent=2), file=out)
    require(encode(json.loads(target.read_bytes())) == encode(result), "readback mismatch")
    print(result.get("status", "prepared"), result.get("total", {}), fingerprint(target))
    return int(result.get("status") not in (None, "passed", "sealed"))


if __name__ == "__main__":
    raise SystemExit(main())
