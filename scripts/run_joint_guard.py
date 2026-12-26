"""Freeze the raw histories and guard policy, then run two independent producers."""

from argparse import ArgumentParser
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.run_octahedron_trajectory import (
    MANIFEST, checksum, digest, path, read_report, reference, require, write_new,
)

OUT = ROOT / "outputs"
DATE = "-2026-12-23"
STEM = OUT / ("joint-guard"+DATE)
HAVEL = OUT / "safe-commit-obstacle-path-protocol-2026-10-18.json"
HAVEL_OFF = OUT / "safe-commit-obstacle-path-2026-10-18-off.json.gz"
GROUPS = ("guard-maps", "coverage-drawing", "barrier-decisions")


def cases():
    """Extract raw inputs only. The archival off records are not needed for this function."""
    rows = []
    for group in GROUPS:
        items = read_report(OUT / (group+DATE+".inputs.json.gz"))["cases"]
        for item in items:
            a = item["adapted"]
            require(item["audit"]["passed"] and not item["extra"] and item["mode"] == "off"
                    and len(a["contact_document"]["sides"]) <= 15, "unexpected archived input")
            rows.append({"family": item["family"], "strokes": item["strokes"], "id": item["id"],
                         "group": group, "raw": a["contact_document"], "adapted": a,
                         "geometry": a["geometry"], "input_sha256": digest(item)})
    rows.append({"family": "Havel", "strokes": None, "id": 0, "group": "abstract",
                 "raw": read_report(HAVEL)["raw"], "adapted": None, "geometry": None,
                 "input_sha256": digest(read_report(HAVEL)["raw"])})
    require(len(rows) == 139 and rows[137]["strokes"] == 30, "archive dimensions")
    return rows


def manifest(rows):
    """Freeze upstream bytes, sources, histories and exact budgets."""
    sources = dict(read_report(MANIFEST)["source_sha256"])

    def bind(f):
        """Check that all pre-existing identities agree."""
        r = reference(f)
        require(sources.setdefault(r["path"], r["sha256"]) == r["sha256"], "source drift")

    for f in (MANIFEST, HAVEL, HAVEL_OFF, Path(__file__), ROOT/"docs"/("JOINT_GUARD_PROTOCOL"+DATE+".md")):
        bind(f)
    for name in ("guard_decomposition", "joint_guard", "ternary_elimination", "automatic_blocks",
                 "run_octahedron_trajectory", "three_port_transfer", "ternary_bag_join", "rim_projection",
                 "run_private_leaf_frame", "octahedron_drawing"):
        bind(ROOT/"scripts"/(name+".py"))
    for group in GROUPS:
        index = OUT/(group+DATE+".index.json")
        bind(index)
        for ref in read_report(index)["files"]:
            require(reference(ROOT/ref["path"]) == ref, "bad input seal")
            bind(ROOT/ref["path"])
    for file, value in sources.items():
        require(checksum(ROOT/file) == value, "changed "+file)
    return {"sources": sources, "seed": None, "seconds": 900, "node_limit": 2000000,
            "limits": dict(step_limit=33, max_cut=2, state_limit=50000, subset_limit=4096,
                           cell_limit=2000000, split=True),
            "controls": ["max_cut", "state_limit", "subset_limit", "cell_limit", "step_limit"],
            "cases": [{k: r[k] for k in ("family", "strokes", "group", "id", "input_sha256")}
                      for r in rows]}


def main():
    """Only the off arm imports the old producer. Guard decisions have no access to its trace."""
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("plan", "guard", "off"))
    ap.add_argument("--stem", type=Path, default=STEM)
    args = ap.parse_args()
    stage, stem = args.action, args.stem
    start = monotonic()
    rows = cases()
    plan = manifest(rows)
    p = path(stem, "plan.json.gz")
    if stage == "plan":
        write_new(p, plan)
        print(reference(p))
        return
    require(plan == read_report(p), "plan drift")
    if stage == "off":
        from scripts.quaternary_nogood_ablation import solve_ablation
    else:
        from scripts.joint_guard import solve
    results, controls = [], {}
    for row in rows:
        if stage == "off" and row["group"] != "guard-maps":
            continue
        begin = monotonic()
        require(begin-start < plan["seconds"], "incomplete")
        if stage == "off":
            r = solve_ablation(row["raw"], geometry=row["geometry"], adapted=row["adapted"],
                               step_limit=32, mode="off")
        else:
            r = solve(row["raw"], geometry=row["geometry"], **plan["limits"])
        results.append({"input_sha256": row["input_sha256"], "seconds": monotonic()-begin,
                        "result": r})
    if stage == "guard":
        row = rows[137]
        for key in plan["controls"]:
            controls[key] = solve(row["raw"], geometry=row["geometry"], **{**plan["limits"], key: 0})
    record = path(stem, stage+".json.gz")
    write_new(record, dict(results=results, controls=controls))
    require(monotonic()-start < plan["seconds"], "incomplete")
    index = {"records": len(results), "plan": reference(p), "producer": reference(record),
             "seconds": monotonic()-start}
    write_new(path(stem, stage+".index.json"), index)
    print(index)


if __name__ == "__main__":
    main()
