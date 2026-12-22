"""Preserve all producer choices while owning private propagation snapshots."""

import ast
from copy import deepcopy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.quaternary_low_color import GEOMETRIC_SCHEDULE
from scripts.quaternary_triangle_saturation_owned_low_color import (
    IMPLEMENTATION_VERSION, INNER_POLICY, POLICY, solve_owned_contacts,
    solve_owned_triangle_saturation,
)
from scripts.quaternary_triangle_saturation_prefilter_low_color import (
    solve_prefilter_contacts, solve_prefilter_triangle_saturation,
)
from scripts.validate_global_restart import export_geometries
from tests.test_quaternary_conditional_diamond_contacts import diamond_trial_document
from tests.test_quaternary_logical_neq import document, six_side_fixture
from tests.test_quaternary_triangle_saturation_contacts import (
    raw_saturation_trial_document, saturation_trial_document,
)
from tests.test_quaternary_triangle_saturation_owned_contacts import canonical, mutable_ids, nested_chain_document


class TriangleSaturationOwnedLowColorTests(unittest.TestCase):
    """Synthetic wrapper checks include rejected trials and boundary lifetimes."""

    def test_inner_complete_json_and_telemetry_match_with_rejections_and_nested_rounds(self):
        for raw in (diamond_trial_document(), saturation_trial_document(), nested_chain_document(),
                    document(["A", "B", "C"], [("A", "B")], anchors={"A": 1})):
            with self.subTest(sides=raw["sides"]):
                old_log, new_log = [], []
                old = solve_prefilter_contacts(raw, work_log=old_log)
                new = solve_owned_contacts(raw, work_log=new_log)
                self.assertEqual(canonical(new), canonical(old))
                self.assertEqual(canonical(new_log), canonical(old_log))
                self.assertEqual(new["policy"], INNER_POLICY)
                self.assertTrue(all(event["symbol"] == min(event["candidates_before"])
                                    for event in new["events"]))

    def test_raw_wrapper_keeps_learners_complete_envelope_and_rejected_trial(self):
        for raw in (six_side_fixture(), raw_saturation_trial_document()):
            before, old_log, new_log = deepcopy(raw), [], []
            old = solve_prefilter_triangle_saturation(raw, work_log=old_log)
            new = solve_owned_triangle_saturation(raw, work_log=new_log)
            self.assertEqual(canonical(new), canonical(old))
            self.assertEqual(canonical(new_log), canonical(old_log))
            self.assertEqual(raw, before)
            self.assertEqual(new["policy"], POLICY)
            self.assertNotEqual(IMPLEMENTATION_VERSION, POLICY)
            self.assertEqual(json.loads(canonical(new)), new)
        self.assertEqual(new["run"]["events"][0]["kind"], "reject")
        self.assertEqual(new["run"]["status"], "solved")

    def test_rejections_and_commits_keep_original_premise_lifetimes(self):
        raw = raw_saturation_trial_document()
        run = solve_owned_triangle_saturation(raw)["run"]
        anchors, states = dict(raw["anchors"]), {}
        for event in run["events"]:
            if event["kind"] == "commit":
                anchors[event["side"]] = event["symbol"]
            else:
                self.assertEqual(event["side"], "P")
                states["P"] = "0111"
            after = run["phases"][event["after_phase"]]["document"]
            self.assertEqual(after.get("anchors", {}), anchors)
            self.assertEqual(after.get("states", {}), states)
            self.assertNotIn("equal_names", after)
        self.assertEqual(run["backtracks"], 0)

    def test_phase_results_input_and_repeated_calls_have_no_mutable_cross_aliases(self):
        raw = raw_saturation_trial_document()
        before = deepcopy(raw)
        first = solve_owned_triangle_saturation(raw)
        second = solve_owned_triangle_saturation(raw)
        second_before = deepcopy(second)
        self.assertFalse(mutable_ids(first) & mutable_ids(raw))
        self.assertFalse(mutable_ids(first) & mutable_ids(second))
        phases = first["run"]["phases"]
        seen = set()
        for phase in phases:
            owned = mutable_ids(phase)
            self.assertFalse(owned & seen)
            seen.update(owned)
        rest = deepcopy(phases[1:])
        phases[0]["outcome"]["domains"][0].clear()
        phases[0]["outcome"]["triangle_saturation"]["rounds"][0]["document"]["lines"].clear()
        first["original_input"]["lines"].clear()
        self.assertEqual(phases[1:], rest)
        self.assertEqual(raw, before)
        self.assertEqual(second, second_before)

    def test_run_final_projection_is_independent_of_final_phase(self):
        run = solve_owned_contacts(nested_chain_document())
        final = run["phases"][run["final_phase"]]["outcome"]
        before = deepcopy(final)
        for key in ("domains", "name_states", "colors"):
            self.assertFalse(mutable_ids(run[key]) & mutable_ids(final[key]))
        run["domains"][0].clear()
        first_side = next(iter(run["name_states"]))
        run["name_states"][first_side]["candidates"].clear()
        self.assertEqual(final, before)

    def test_budget_boundaries_match_before_and_after_rejected_trials(self):
        raw = saturation_trial_document()
        for limits in ({"decision_limit": 0}, {"probe_limit": 0}, {"probe_limit": 1},
                       {"decision_limit": 1}, {"decision_limit": 2, "probe_limit": 3}):
            old_log, new_log = [], []
            old = solve_prefilter_contacts(raw, work_log=old_log, **limits)
            new = solve_owned_contacts(raw, work_log=new_log, **limits)
            self.assertEqual(canonical(new), canonical(old))
            self.assertEqual(canonical(new_log), canonical(old_log))
        for limits in ({"decision_limit": True}, {"decision_limit": -1},
                       {"probe_limit": 1.5}, {"probe_limit": False}):
            with self.assertRaises(ValueError): solve_owned_contacts(raw, **limits)

    def test_terminal_producers_skip_detector_and_validate_optional_work_log(self):
        for raw in (document(["A"], anchors={"A": 4}),
                    document(["A", "B"], [("A", "B")], anchors={"A": 1, "B": 1})):
            work = []
            with patch("scripts.quaternary_triangle_saturation_owned_contacts.find_triangle_saturations_prefilter",
                       side_effect=AssertionError("terminal detector")):
                result = solve_owned_triangle_saturation(raw, decision_limit=0, probe_limit=0, work_log=work)
            self.assertEqual(canonical(result), canonical(solve_prefilter_triangle_saturation(
                raw, decision_limit=0, probe_limit=0)))
            self.assertEqual(result["run"]["events"], [])
            self.assertEqual(work, [])
            for solver in (solve_owned_contacts, solve_owned_triangle_saturation):
                for invalid in ({}, (), False, 0):
                    with self.assertRaisesRegex(ValueError, "work_log"):
                        solver(raw, decision_limit=0, probe_limit=0, work_log=invalid)

    def test_geometry_frame_fallback_and_validation_are_unchanged(self):
        # Only an empty synthetic frame is exported; no frozen dataset is run.
        rows = export_geometries([{"key": "owned-synthetic-empty", "document": {
            "frame": {"width": 900, "height": 600}, "strokes": []}}])
        self.assertEqual(rows[0]["status"], "geometry_ok")
        geometry = rows[0]["geometry"]
        bounded = next(i for i in range(len(geometry["faces"])) if i != geometry["outerFace"])
        raw = adapt_exported_geometry(geometry, anchors={f"S{bounded}": 1})["contact_document"]
        old = solve_prefilter_triangle_saturation(raw, geometry=geometry)
        new = solve_owned_triangle_saturation(raw, geometry=geometry)
        self.assertEqual(canonical(new), canonical(old))
        self.assertEqual(new["run"]["schedule"], GEOMETRIC_SCHEDULE)
        self.assertEqual(new["run"]["events"][0]["selection"]["selection_group"], "frame-only-fallback")
        invalid = deepcopy(geometry)
        invalid["faceOfDart"][0] = True
        with self.assertRaises(ValueError): solve_owned_triangle_saturation(raw, geometry=invalid)

    def test_raw_premise_boundaries_and_no_oracle_dependency_are_preserved(self):
        for extra in ({"states": {"A": "0111"}}, {"equal_names": [["A", "B"]]},
                      {"different_names": [["A", "B"]]}):
            with self.assertRaises(ValueError):
                solve_owned_triangle_saturation(document(["A", "B"], **extra))
        with patch("scripts.exact_extendibility_oracle.solve_exact", side_effect=AssertionError("oracle")):
            result = solve_owned_triangle_saturation(six_side_fixture())
        self.assertFalse(result["oracle_feedback_to_producer"])
        self.assertFalse(result["old_colors_read"])
        root = Path(__file__).resolve().parents[1]
        for name in ("quaternary_triangle_saturation_owned_contacts.py", "quaternary_triangle_saturation_owned_low_color.py"):
            tree = ast.parse((root / "scripts" / name).read_text(encoding="utf-8"))
            self.assertFalse(any("oracle" in (node.module or "") for node in ast.walk(tree)
                                 if isinstance(node, ast.ImportFrom)))


if __name__ == "__main__":
    unittest.main()
