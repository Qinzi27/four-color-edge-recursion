"""Standalone coverage audit for one ordered drawing or raw face-contact graph.

No colors are fed to the frozen decision process. All hypothetical cutset
assignments are local to the count. They never become user commitments.
"""

from argparse import ArgumentParser
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.automatic_blocks import K, evaluate, recognize, require
from scripts.ternary_elimination import analyze


def reduce_width(data, extra=None, *, max_cut=3, subset_limit=4096, state_limit=50000):
    """Try width three, then the smallest structural cutset up to max_cut.

    A structural probe may use color 1 as a placeholder on deleted sites:
    the order depends only on the set of unpinned identities, and even a
    conflicting pin tuple is structurally tested. Always sum every color
    tuple on the first success. Keep failure DAGs for minimality checks.
    """
    require(type(max_cut) is int and 0 <= max_cut <= 5 and type(subset_limit) is int
            and subset_limit >= 0, "invalid cutset budget")
    sides, edges = data["sides"], data["edges"]
    extra = extra or {}
    require(not set(extra) & data["anchors"].keys(), "anchor reassignment")
    base = {**data["anchors"], **extra}
    free = [v for v in sides if v not in base]
    result = {"status": "unknown", "cut": None, "count": None, "witness": None, "failed": [],
              "branches": [], "max_cut": max_cut, "state_limit": state_limit, "subset_limit": subset_limit}
    for n in range(min(max_cut, len(free))+1):
        for cut in combinations(free, n):
            if len(result["failed"]) >= subset_limit:
                result["reason"] = "subset_limit"
                return result
            first = analyze(sides, edges, {**base, **dict.fromkeys(cut, 1)}, state_limit=state_limit)
            if first["status"] == "unknown":
                result.update(reason="order_limit", interrupted=first)
                return result
            if first["status"] == "uncovered":
                result["failed"].append(first)
                continue
            result["cut"] = list(cut)
            total, witness = 0, None
            for i, word in enumerate(product(K, repeat=n)):
                record = first if i == 0 else analyze(sides, edges, {**base, **dict(zip(cut, word))},
                                                       state_limit=state_limit)
                if record["status"] not in ("sat", "unsat"):
                    result.update(reason="branch_incomplete", interrupted=record)
                    return result
                result["branches"].append(record)
                total += record["count"]
                witness = witness or record["witness"]
            result.update(status="sat" if total else "unsat", count=total, witness=witness)
            return result
    result["status"] = "uncovered"
    return result


def from_drawing(document):
    """Export geometry, orient the frame and verify all raw separators."""
    from scripts.run_octahedron_trajectory import (
        adapt_exported_geometry, audit_geometry, build_whole_lines, digest, export_geometries,
    )
    geometry = export_geometries([{"key": digest(document), "document": document}])[0]["geometry"]
    model = build_whole_lines(geometry)
    dart = next(row for row in model.lines if row["id"] == "frame")["spans"][0]["dart"]
    a, b = ["S"+str(model.plane_map.face_of_dart[i]) for i in (dart, dart ^ 1)]
    require(a == "S"+str(geometry["outerFace"]) and a != b, "frame orientation")
    adapted = adapt_exported_geometry(geometry, anchors={a: 1, b: 2}, drawing=document)
    receipt, edges = audit_geometry(geometry, adapted)
    require(receipt["passed"], "geometry audit")
    return adapted["contact_document"], {"geometry_sha256": digest(geometry), "receipt": receipt,
                                          "edge_indices": [list(e) for e in edges]}


def inspect_document(doc, max_cut=3):
    """Compute two independently defined levels of coverage on the *same* raw graph."""
    if "strokes" in doc:
        raw, source = from_drawing(doc)
    else:
        raw, source = doc, None
    plan = recognize(raw)
    structural = evaluate(plan)
    fallback = reduce_width(plan["data"], max_cut=max_cut)
    if plan["status"] == "covered" and fallback["status"] != "unknown":
        require(fallback["cut"] == [] and structural["status"] == fallback["status"],
                "block and separator certificates disagree")
    return {"geometry": source, "recognition": plan, "blocks": structural, "width_three": fallback}


def main():
    """Read an existing project drawing or contact JSON and create a new certificate."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--max-cut", type=int, choices=range(6), default=3)
    args = parser.parse_args()
    require(not args.output.exists(), "fresh output required")
    doc = json.loads(args.input.read_text(encoding="utf-8-sig"))
    result = inspect_document(doc, args.max_cut)
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        f.write("\n")
    record = result["width_three"]
    print({"block_coverage": result["recognition"]["status"],
           "status": record["status"], "conditioned": record["cut"], "count": record["count"]})
    return int(record["status"] not in ("sat", "unsat"))


if __name__ == "__main__":
    raise SystemExit(main())
