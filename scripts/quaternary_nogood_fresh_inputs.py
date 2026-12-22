"""Declare a complete finite grid-diagonal census without computing any colors.

The four rectangles each have three choices: absent, descending diagonal, or
ascending diagonal.  The 81 terminal choices and every fixed-order construction
prefix give 84 exact stroke-set drawings.  This is not an enumeration of all
plane maps, all insertion orders, or graph-isomorphism classes.
"""

from copy import deepcopy
import gzip
from hashlib import sha256
import json
from pathlib import Path

from scripts.current_corpus import stroke_set_key


ROOT = Path(__file__).resolve().parents[1]
VERSION = "quaternary-nogood-fresh-grid-diagonals-inputs-v1"
FAMILY = "two-by-two-grid-single-cell-diagonals"
FRAME = {"width": 900, "height": 600}
CELLS = ((0, 0, 450, 300), (450, 0, 900, 300),
         (0, 300, 450, 600), (450, 300, 900, 600))
BASE_STROKES = (
    {"a": [450, 0], "b": [450, 600]},
    {"a": [0, 300], "b": [450, 300]},
    {"a": [450, 300], "b": [900, 300]},
)
PRIOR_PATHS = (
    "outputs/structural-restart-full-2026-09-21.json.gz",
    "outputs/extendibility-grid-subsets-manifest-2026-09-21.json",
    "outputs/prior-operations-factorial-2026-09-20.json.gz",
    "outputs/quaternary-triangle-saturation-manifest-2026-10-01.json.gz",
)


def build_fresh_inputs():
    """Enumerate all trit choices and preserve their legal insertion histories.

    Each base stroke splits exactly one rectangle.  Each subsequent stroke is
    the only diagonal in its cell, so its open segment lies within one current
    face and cannot cross an earlier diagonal.  Face counts include the exterior.
    Records retain source order; only the identity key ignores order/direction.
    """
    records, histories, by_key = [], [], {}
    for code in range(3 ** 4):
        trits = [(code // (3 ** cell)) % 3 for cell in range(4)]
        strokes = deepcopy(list(BASE_STROKES))
        for (x0, y0, x1, y1), trit in zip(CELLS, trits):
            if trit == 1:
                strokes.append({"a": [x0, y0], "b": [x1, y1]})
            elif trit == 2:
                strokes.append({"a": [x0, y1], "b": [x1, y0]})
        history_id = f"grid-diagonals-choice-{code:02d}"
        prefix_keys = []
        for step in range(len(strokes) + 1):
            document = {"frame": dict(FRAME), "strokes": deepcopy(strokes[:step])}
            key = stroke_set_key(document)
            if key not in by_key:
                row = {"id": f"grid-diagonals-{len(records):03d}", "key": key,
                       "document": document, "family": FAMILY, "families": [FAMILY],
                       "aliases": [], "expected_global_faces": 2 + step}
                records.append(row)
                by_key[key] = row
            row = by_key[key]
            if row["document"] != document or row["expected_global_faces"] != 2 + step:
                raise AssertionError("stroke-key collision or inconsistent ordered prefix")
            row["aliases"].append({"history": history_id, "step": step})
            prefix_keys.append(key)
        histories.append({"id": history_id, "family": FAMILY, "trits": trits,
                          "ordered_strokes": strokes, "prefix_keys": prefix_keys,
                          "terminal_key": prefix_keys[-1]})
    return {
        "version": VERSION, "records": records, "histories": histories,
        "generation": {
            "frame": dict(FRAME), "cells_row_major": [list(cell) for cell in CELLS],
            "cell_states": {"0": "absent", "1": "top-left to bottom-right",
                            "2": "bottom-left to top-right"},
            "enumeration": "code 0..80; cell i = floor(code / 3**i) modulo 3",
            "base_strokes": deepcopy(list(BASE_STROKES)),
            "history_count": len(histories), "terminal_choices": 3 ** 4,
            "prefix_references": sum(len(row["prefix_keys"]) for row in histories),
            "distinct_input_drawings": len(records), "random_seeds": [],
            "maximum_source_strokes": 7, "expected_global_face_range": [2, 9],
            "all_insertion_orders": False, "outcome_filtering": False,
            "color_symmetry": "one bounded face is fixed to color 1 by the runner",
            "deduplication": "frame and exact undirected stroke set, not graph isomorphism",
            "construction_order": "three base splits, then selected diagonals in row-major cell order",
            "prefix_initialization": "restart from raw geometry and fresh anchor for every drawing",
            "colors_inherited_between_prefixes": False,
            "geometry_validation_performed_by_generator": False,
            "propagation_performed": False, "oracle_performed": False,
            "scope": "complete declared 3**4 discrete choices and their fixed-order prefixes; correlated inputs, not all plane maps",
        },
    }


def _drawing_keys(value):
    """Read only actual frame/strokes objects; ignore archived color answers.

    Recursion finds nested input documents as well as top-level inventories.
    A document is recognized structurally and hashed only by its geometry.
    Stopping at documents prevents treating strokes as further case records.
    """
    if isinstance(value, dict):
        if isinstance(value.get("frame"), dict) and isinstance(value.get("strokes"), list):
            strokes = value["strokes"]
            if all(isinstance(item, dict) and "a" in item and "b" in item for item in strokes):
                yield stroke_set_key(value)
                return
        for item in value.values():
            yield from _drawing_keys(item)
    elif isinstance(value, list):
        for item in value:
            yield from _drawing_keys(item)


def _declared_subset_keys(archive, known_keys):
    """Bind a key-only historical selection to previously recovered drawings."""
    declared = archive["declared_selection_keys"]
    record_keys = [row["key"] for row in archive["records"]]
    encoded = json.dumps(declared, sort_keys=True, separators=(",", ":"),
                         ensure_ascii=False).encode("utf-8")
    if (len(declared) != len(set(declared)) or len(record_keys) != len(declared)
            or set(record_keys) != set(declared)
            or sha256(encoded).hexdigest() != archive["selection_sha256"]
            or not set(declared).issubset(known_keys)):
        raise AssertionError("historical key-only selection lacks complete drawing provenance")
    return set(declared)


def prior_overlap(records):
    """Bind exact overlap against four named archives, without outcome filtering.

    This finite comparison is deliberately not described as searching every
    historical file or testing topological novelty.  All 84 inputs remain in
    the formal census regardless of overlap.  Missing archives are an error.
    """
    inputs, counts, methods, old_keys = {}, {}, {}, set()
    for name in PRIOR_PATHS:
        encoded = (ROOT / name).read_bytes()
        inputs[name] = sha256(encoded).hexdigest()
        if name.endswith(".gz"):
            encoded = gzip.decompress(encoded)
        archive = json.loads(encoded)
        keys = set(_drawing_keys(archive))
        methods[name] = "actual frame/strokes documents"
        if name == PRIOR_PATHS[2]:
            # This archive stores geometry and keys rather than source strokes.
            # Its complete selection must be a verified subset of the earlier
            # full drawing archive; no unbound hash is accepted as provenance.
            keys.update(_declared_subset_keys(archive, old_keys))
            methods[name] = "declared selection and record keys bound to preceding full drawing archive"
        counts[name] = len(keys)
        old_keys.update(keys)
    keys = [row["key"] for row in records]
    if len(keys) != len(set(keys)):
        raise AssertionError("fresh census contains duplicate drawing keys")
    return {"input_sha256": inputs, "source_counts": counts, "source_methods": methods,
            "prior_distinct_keys": len(old_keys),
            "overlap_keys": [key for key in keys if key in old_keys],
            "new_keys": [key for key in keys if key not in old_keys],
            "scope": "exact frame/stroke keys found in four named archives; not all historical files or graph isomorphism; no input excluded"}
