"""Freeze transfer inputs, seal every compiled triple, then audit by raw words."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.three_port_transfer import ThreePortTransfer

SOURCES = ["scripts/rim_projection.py", "scripts/three_port_transfer.py",
           "scripts/verify_three_port_transfer.py", "docs/THREE_PORT_TRANSFER_PROTOCOL-2026-12-23.md"]
K = [1, 2, 3, 4]


def require(ok, reason):
    """Retain checks under optimized Python."""
    if not ok:
        raise ValueError(reason)


def raw_case(n, t, parent, restrictions):
    """Build the explicit real-edge graph alongside the compiler description."""
    rim = list("abcd"[:n])
    domains = {x: K for x in ["r", "h", *rim, *parent]}
    domains.update(restrictions)
    edges = [[u, v] for u in ("r", "h") for v in rim]
    edges += [[rim[i-1], rim[i]] for i in range(n)]
    edges += [[x, p] for x, p in parent.items()]
    return {"spec": {"r": "r", "h": "h", "rim": rim, "parent": parent, "lists": domains, "t": t},
            "raw_edges": edges}


def encode(data):
    """Compact deterministic JSON, including array order."""
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf-8")


def digest(data):
    """Return the SHA-256 of exact bytes."""
    return sha256(data).hexdigest()


def save(file, obj):
    """Create a new file exclusively and check its exact bytes."""
    data = encode(obj) + b"\n"
    with file.open("xb") as stream:
        stream.write(data)
    require(file.read_bytes() == data, "readback")
    print(file.name, digest(data))


def plan():
    """Declare the four abstract inputs before compiling any relation."""
    cases = [
        raw_case(4, 2, {"p_b": "b"}, {}),
        raw_case(4, 2, {"p_r": "r", "p_b": "b", "s": "p_b", "z": "p_b", "p_h": "h"},
                 {"p_r": [1, 3], "p_b": [1, 2, 4], "s": [1, 2], "z": [2, 3],
                  "p_h": [2, 4], "a": [1, 3, 4], "b": [1, 3, 4],
                  "c": [1, 3, 4], "d": [1, 3, 4]}),
        raw_case(3, 3, {"p": "a", "s": "p", "z": "s"},
                 {"p": [2, 3], "s": [1, 2], "z": [1, 4], "a": [1, 2]}),
        raw_case(4, 2, {"p_r": "r"}, {"p_r": [2]}),
    ]
    return {"sources": {s: digest((ROOT / s).read_bytes()) for s in SOURCES},
            "cases": cases, "input_sha256": digest(encode(cases)), "seed": None,
            "word_limit": 65536, "seconds_per_stage": 90}


def produce(case):
    """Compile one baseline and every labelled three-site projection."""
    model = ThreePortTransfer(**case["spec"])
    return [model.table(scope) for scope in combinations(sorted(case["spec"]["lists"]), 3)]


def audit(case, compiled, cap, first):
    """Search all raw list words, without branch DP or core projection routines."""
    spec = case["spec"]
    domains = dict(spec["lists"])
    domains["r"] = [a for a in domains["r"] if a == spec["t"]]
    names = sorted(domains)
    legal = []
    scanned = 0
    for word in product(*(domains[x] for x in names)):
        scanned += 1
        require(scanned <= cap, "word limit")
        d = dict(zip(names, word))
        if all(d[x] != d[y] for x, y in case["raw_edges"]):
            legal.append(d)
    triples = list(combinations(names, 3))
    require(len(triples) == len(compiled), "triple coverage")
    differences, excess, true_rows = 0, 0, 0
    for scope, (saved, rows) in zip(triples, compiled):
        truth = {tuple(d[x] for x in scope) for d in legal}
        require(saved == list(scope) and rows == [list(v) for v in sorted(truth)], "projection mismatch")
        true_rows += len(truth)
        pairs = {(i, j): {(v[i], v[j]) for v in truth} for i, j in combinations(range(3), 2)}
        size = sum(all((w[i], w[j]) in table for (i, j), table in pairs.items())
                   for w in product(K, repeat=3))
        differences += int(size > len(truth))
        excess += size - len(truth)
    receipt = {"words": scanned, "solutions": len(legal), "triples": len(triples),
               "cells": len(triples)*64, "true_rows": true_rows, "pair_gap_triples": differences,
               "pair_excess": excess, "solutions_sha256": digest(encode(legal))}
    if first:
        scope = ["h", "a", "p_b"]
        target = [1, 3, 4]
        truth = {tuple(d[x] for x in scope) for d in legal}
        false = [w for w in product(K, repeat=3) if w not in truth and all(
            any((v[i], v[j]) == (w[i], w[j]) for v in truth) for i, j in combinations(range(3), 2))]
        witnesses = [next(d for d in legal if d[scope[i]] == target[i] and d[scope[j]] == target[j])
                     for i, j in combinations(range(3), 2)]
        require(len(truth) == 30 and len(false) == 6 and tuple(target) in false, "facial example")
        receipt["face_example"] = {"scope": scope, "allowed": len(truth), "extra": false,
                                   "target": target, "witnesses_01_02_12": witnesses}
    return receipt


def main():
    """Refuse stale plans, partial producer archives, and output collisions."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "produce", "check"])
    parser.add_argument("--stem", default="three-port-transfer-2026-12-23")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    require(Path(args.stem).name == args.stem, "invalid name")
    checking = args.stage == "check"
    require(args.output is None or checking, "check-only output")
    files = [ROOT / "outputs" / (args.stem + "." + p + ".json") for p in ("plan", "producer", "check")]
    start = monotonic()
    frozen = plan()
    if args.stage == "prepare":
        save(files[0], frozen)
        return 0
    manifest = files[0].read_bytes()
    require(frozen == json.loads(manifest), "source or input drift")
    out = (args.output or files[2]) if checking else files[1]
    require(not out.exists(), "choose fresh target")
    result = {"plan_sha256": digest(manifest), "cases": [], "oracle_feedback": False}
    try:
        if checking:
            payload = files[1].read_bytes()
            result["producer_sha256"] = digest(payload)
            batch = json.loads(payload)
            require(batch["plan_sha256"] == result["plan_sha256"] and batch["status"] == "sealed"
                    and len(batch["cases"]) == len(frozen["cases"]), "incomplete batch")
        for i, raw in enumerate(frozen["cases"]):
            record = (audit(raw, batch["cases"][i], frozen["word_limit"], i == 0)
                      if checking else produce(raw))
            result["cases"].append(record)
            if monotonic()-start > frozen["seconds_per_stage"]:
                raise TimeoutError
        require(plan() == frozen, "changed sources")
        result["status"] = "passed" if checking else "sealed"
    except (TimeoutError, MemoryError):
        result["status"] = "unknown"
    except ValueError as exc:
        result.update(status="disagreement", reason=str(exc))
    result["seconds"] = monotonic()-start
    save(out, result)
    print(result["status"])
    return int(result["status"] not in {"passed", "sealed"})


if __name__ == "__main__":
    raise SystemExit(main())
