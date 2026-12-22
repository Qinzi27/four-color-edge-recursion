"""Check finite census coverage and legal coordinate construction, without colors."""

from copy import deepcopy
from itertools import product
from hashlib import sha256
import json
import unittest
from unittest.mock import patch

from scripts.current_corpus import stroke_set_key
from scripts.quaternary_nogood_fresh_inputs import (
    BASE_STROKES, CELLS, build_fresh_inputs, _drawing_keys, _declared_subset_keys,
)


class FreshInputTests(unittest.TestCase):
    """Enumeration claims are verified independently of geometry or propagation."""

    def test_complete_choices_and_counts(self):
        census = build_fresh_inputs()
        self.assertEqual(len(census["records"]), 84)
        self.assertEqual(len(census["histories"]), 81)
        self.assertEqual({tuple(h["trits"]) for h in census["histories"]}, set(product(range(3), repeat=4)))
        self.assertEqual(sum(len(h["prefix_keys"]) for h in census["histories"]), 540)
        self.assertEqual(len({h["terminal_key"] for h in census["histories"]}), 81)

    def test_all_ordered_prefixes_present(self):
        census = build_fresh_inputs()
        lookup = {row["key"]: row for row in census["records"]}
        for history in census["histories"]:
            for step, key in enumerate(history["prefix_keys"]):
                record = lookup[key]
                self.assertEqual(record["document"]["strokes"], history["ordered_strokes"][:step])
                self.assertEqual(record["expected_global_faces"], step + 2)
                self.assertIn({"history": history["id"], "step": step}, record["aliases"])
        self.assertEqual(sum(len(r["aliases"]) for r in lookup.values()), 540)

    def test_exact_cell_diagonals_and_base_order(self):
        for history in build_fresh_inputs()["histories"]:
            self.assertEqual(history["ordered_strokes"][:3], list(BASE_STROKES))
            expected = []
            for trit, (x0, y0, x1, y1) in zip(history["trits"], CELLS):
                if trit:
                    a, b = (([x0, y0], [x1, y1]) if trit == 1 else ([x0, y1], [x1, y0]))
                    expected.append({"a": a, "b": b})
            self.assertEqual(history["ordered_strokes"][3:], expected)

    def test_exact_keys_with_unmodified_source_order(self):
        census = build_fresh_inputs()
        self.assertEqual([len(r["document"]["strokes"]) for r in census["records"][:4]], [0, 1, 2, 3])
        self.assertEqual([r["key"] for r in census["records"]], [stroke_set_key(r["document"]) for r in census["records"]])
        self.assertEqual({r["expected_global_faces"] for r in census["records"]}, set(range(2, 10)))

    def test_no_cross_call_mutation(self):
        first = build_fresh_inputs()
        expected = deepcopy(first)
        first["records"][1]["document"]["strokes"][0]["a"][0] = -9
        first["histories"][0]["ordered_strokes"][0]["a"][0] = -8
        self.assertEqual(build_fresh_inputs(), expected)

    def test_key_collision_is_not_silently_deduplicated(self):
        with patch("scripts.quaternary_nogood_fresh_inputs.stroke_set_key", return_value="collision"):
            with self.assertRaises(AssertionError):
                build_fresh_inputs()

    def test_drawing_extraction_ignores_color_answers(self):
        drawing = build_fresh_inputs()["records"][1]["document"]
        archive = {"original": {"document": drawing}, "colors": {"S0": 1}, "events": [{"status": "solved"}]}
        self.assertEqual(list(_drawing_keys(archive)), [stroke_set_key(drawing)])
        archive["colors"] = {"S0": 4}
        self.assertEqual(list(_drawing_keys(archive)), [stroke_set_key(drawing)])

    def test_declared_boundaries(self):
        generation = build_fresh_inputs()["generation"]
        for key in ("all_insertion_orders", "outcome_filtering", "colors_inherited_between_prefixes",
                    "geometry_validation_performed_by_generator", "propagation_performed", "oracle_performed"):
            self.assertIs(generation[key], False)
        self.assertEqual(generation["random_seeds"], [])

    def test_key_only_archive_requires_full_known_drawing_provenance(self):
        declared = ["a", "b"]
        archive = {"declared_selection_keys": declared,
                   "records": [{"key": key} for key in declared],
                   "selection_sha256": sha256(json.dumps(declared, sort_keys=True,
                       separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()}
        self.assertEqual(_declared_subset_keys(archive, {"a", "b", "c"}), {"a", "b"})
        with self.assertRaises(AssertionError):
            _declared_subset_keys(archive, {"a"})
        damaged = deepcopy(archive)
        damaged["records"][1]["key"] = "a"
        with self.assertRaises(AssertionError):
            _declared_subset_keys(damaged, {"a", "b"})
        damaged = deepcopy(archive)
        damaged["selection_sha256"] = "changed"
        with self.assertRaises(AssertionError):
            _declared_subset_keys(damaged, {"a", "b"})


if __name__ == "__main__":
    unittest.main()
