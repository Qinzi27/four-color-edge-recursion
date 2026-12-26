"""Freeze nineteen canonical pin controls and archive both 12-site closures."""

from argparse import ArgumentParser
from copy import deepcopy
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.run_private_leaf_frame import (
    canonical, checksum, read_report, reference, require, same, write_new,
)


BASE = ROOT / "outputs/octahedron-gaps-2026-12-23"
PLAN = BASE.with_suffix(".plan.json.gz")
OUTPUT = BASE.with_suffix(".closures.json.gz")
MAP = ROOT / "outputs/octahedron-trajectory-2026-12-23.plan.json.gz"
PINS = ROOT / "outputs/octahedron-pins-2026-12-23.json"
FILES = [Path(__file__), ROOT / "scripts/check_octahedron_gaps.py",
         ROOT / "scripts/verify_octahedron_pins.py", ROOT / "scripts/run_private_leaf_frame.py",
         ROOT / "docs/OCTAHEDRON_GAPS_PROTOCOL-2026-12-23.md", MAP, PINS]


def freeze():
    """Rebuild the complete cases using only checked drawing input and labels."""
    require(checksum(MAP) == "fdb7700047afbcfad35e6f29262565942e91b1177ded4a1593461dd51ac6b45b"
            and checksum(PINS) == "fc8a52afb375af91747a0f4aa928ffd84c8ffe138ef1f411024c9dbb8eaa5d9e",
            "changed prior experiment")
    parent, census = read_report(MAP), read_report(PINS)
    sources = dict(parent["sources"])
    sources.update(census["sha256"])
    for name, digest in sources.items():
        require(checksum(ROOT / name) == digest, "frozen source drift: " + name)
    for file in FILES:
        ref = reference(file)
        sources[ref["path"]] = ref["sha256"]
    label = parent["mapping"]
    drawing = parent["cases"][27]
    require(drawing["id"] == drawing["strokes"] == 27 and drawing["audit"]["passed"],
            "wrong drawing control")
    raw = drawing["adapted"]["contact_document"]
    require(set(raw) == {"sides", "lines", "anchors", "states", "point_contacts"}
            and not raw["states"] and len(raw["sides"]) == 12 and set(label.values()) == set(raw["sides"]),
            "unexpected inputs")
    same(raw["anchors"], {label["r"]: 2, label["p_r"]: 1}, "wrong initial anchors")
    core_edges = "ra rb rc rd ha hb hc hd ab bc cd da".split()
    expected = {frozenset((label[x], label[y])) for x, y in core_edges}
    expected.update(frozenset((label[x], label["p_"+x])) for x in "rhabcd")
    actual = {frozenset((line["left"], line["right"])) for line in raw["lines"]
              if line["kind"] == "separator"}
    require(len(actual) == 18 and actual == expected, "wrong 12-site adjacency")
    cases = []
    for sites in ("", "a", "b", "c", "d", "ac", "bd"):
        for color in ((1, 3, 4) if sites else (None,)):
            document = deepcopy(raw)
            document["anchors"][label["p_h"]] = 2
            for x in sites:
                document["anchors"][label["p_"+x]] = color
            cases.append({"id": len(cases), "sites": sites, "color": color, "document": document})
    return {"sources": sources, "mapping": label, "seed": None, "soft_seconds": 180,
            "cases": cases, "oracle_feedback": False, "production_decisions": 0}


def produce(plan, start):
    """Finish both raw closures on every representative without exact feedback."""
    from scripts.quaternary_contact_model import propagate_contacts
    from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts
    rows = []
    for case in plan["cases"]:
        raw = case["document"]
        before = canonical(raw)
        plain = propagate_contacts(deepcopy(raw))
        structural = propagate_owned_contacts(deepcopy(raw))
        require(before == canonical(raw), "case changed")
        rows.append({"id": case["id"], "plain": plain, "structural": structural})
        if monotonic()-start > plan["soft_seconds"]:
            raise TimeoutError("incomplete production")
    return {"plan": reference(PLAN), "rows": rows, "seconds": monotonic()-start}


def main():
    """Prepare and produce are separate processes with exclusive output names."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "produce"))
    args = parser.parse_args()
    start = monotonic()
    dest = PLAN if args.stage == "prepare" else OUTPUT
    require(not dest.exists(), "frozen destination already exists")
    value = freeze()
    if args.stage == "produce":
        same(value, read_report(PLAN), "frozen inputs differ")
        value = produce(value, start)
    if monotonic()-start > 180:
        raise TimeoutError("stage incomplete")
    write_new(dest, value)
    same(read_report(dest), value, "artifact readback")
    print(reference(dest))


if __name__ == "__main__":
    main()
