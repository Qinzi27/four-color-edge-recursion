"""Check genuinely fresh initialization and the complete frozen-policy pipeline."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import combinations
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_fresh as core
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.validate_global_restart import export_geometries
from tests.test_quaternary_nogood_chain import matrix_contains, retained_assignments
from tests.test_quaternary_scoped_nogoods import legal_assignments, make_document


class FreshNogoodTests(unittest.TestCase):
    """The small exhaustive controls do not stand in for unseen plane-map inputs."""

    @classmethod
    def setUpClass(cls):
        """Use reusable small inputs; none includes an old coloring or history."""
        cls.raw = make_document(["A", "B", "C"])
        cls.solved = make_document(["A"], anchors={"A": 1})
        cls.conflicting = make_document(["A", "B"], [("A", "B")], anchors={"A": 1, "B": 1})

    def test_initialization_has_zero_budgets_and_never_selects_a_color(self):
        with patch.object(core, "solve_triangle_saturation", wraps=core.solve_triangle_saturation) as initialize, \
                patch("scripts.quaternary_triangle_saturation_low_color._select_side",
                      side_effect=AssertionError("initialization tried a future color")):
            result = core.solve_fresh_nogood(self.raw, step_limit=12)
        self.assertEqual(initialize.call_count, 1)
        self.assertEqual(initialize.call_args.kwargs, {"geometry": None, "decision_limit": 0, "probe_limit": 0})
        scope = result["base"]["scope"]
        run = scope["prefix"]["run"]
        self.assertEqual((scope["event_count"], scope["commitments"], scope["assumptions"]), (0, {}, {}))
        self.assertEqual((run["events"], len(run["phases"]), run["final_phase"]), ([], 1, 0))
        self.assertEqual([run[k] for k in ("choices", "probes", "rejections", "backtracks", "decision_limit", "probe_limit")],
                         [0] * 6)
        self.assertEqual(scope["source_envelope_sha256"], history._digest(scope["prefix"]))

    def test_zero_chain_budget_still_counts_the_separate_fresh_first_step(self):
        result = core.solve_fresh_nogood(self.raw, step_limit=0)
        self.assertEqual((result["first_step"]["kind"], result["first_step"]["literal"]), ("commit", ["A", 1]))
        self.assertEqual(result["chain"]["seed_step"], result["first_step"])
        self.assertEqual(result["chain"]["events"], [])
        self.assertEqual(result["chain"]["initial_state"]["commitments"], {"A": 1})
        self.assertEqual(result["chain"]["stop_reason"], "step-limit-exhausted")

    def test_current_side_pair_census_is_complete_in_order_and_capped_at_32(self):
        result = core.solve_fresh_nogood(make_document(["A", "B", "C", "D"]), step_limit=0)
        selection = result["selection"]
        self.assertEqual((selection["next_side"], selection["available_pairs"], selection["truncated"]),
                         ("A", 48, True))
        expected = [[["A", a], [other, b]] for a in range(1, 5)
                    for other in ("B", "C", "D") for b in range(1, 5)][:32]
        self.assertEqual(selection["pairs"], expected)
        self.assertEqual([probe["pair"] for probe in result["probes"]], expected)
        self.assertTrue(all(probe["base"] == result["base"] for probe in result["probes"]))
        self.assertEqual(result["closure"]["records"], [])
        self.assertTrue(all(probe["status"] == "inconclusive" for probe in result["probes"]))

    def test_initial_conflict_preserves_evidence_without_fabricating_a_seed(self):
        with patch.object(core, "take_low_color_step", side_effect=AssertionError("conflict has no seed")), \
                patch.object(core, "continue_low_color_chain", side_effect=AssertionError("conflict has no chain")), \
                patch.object(history, "propagate_history_nogoods", side_effect=AssertionError("conflicting base closure")), \
                patch.object(history, "probe_history_pair", side_effect=AssertionError("conflicting base probe")):
            result = core.solve_fresh_nogood(self.conflicting, step_limit=12)
        self.assertEqual(result["base"]["outcome"]["status"], "conflict")
        self.assertEqual(result["selection"], {"next_side": None, "selection": None,
                                             "available_pairs": 0, "truncated": False, "pairs": []})
        self.assertEqual(result["probes"], [])
        self.assertTrue(all(result[name] is None for name in ("closure", "first_step", "chain")))

    def test_initial_solved_uses_terminal_seed_and_zero_continuation_events(self):
        with patch.object(history, "probe_history_pair", side_effect=AssertionError("terminal probe")):
            result = core.solve_fresh_nogood(self.solved, step_limit=0)
        self.assertEqual(result["base"]["outcome"]["status"], "solved")
        self.assertEqual(result["probes"], [])
        self.assertEqual(result["closure"]["status"], "solved")
        self.assertEqual(result["first_step"]["kind"], "terminal")
        self.assertEqual(result["chain"]["events"], [])
        self.assertEqual(result["chain"]["stop_reason"], "solved")

    def test_invalid_budgets_or_derived_raw_constraints_fail_before_initialization(self):
        for value in (True, False, -1, 1.0, None, "12"):
            with self.subTest(budget=value), \
                    patch.object(core, "solve_triangle_saturation", side_effect=AssertionError("must not initialize")) as call:
                with self.assertRaises(AssertionError):
                    core.solve_fresh_nogood(self.raw, step_limit=value)
                self.assertEqual(call.call_count, 0)
        for field, value in (("states", {"A": "1111"}), ("equal_names", [["A", "B"]]),
                             ("different_names", [])):
            raw = deepcopy(self.raw)
            raw[field] = value
            with self.subTest(field=field), \
                    patch.object(core, "solve_triangle_saturation", side_effect=AssertionError("must not initialize")) as call:
                with self.assertRaises(AssertionError):
                    core.solve_fresh_nogood(raw, step_limit=12)
                self.assertEqual(call.call_count, 0)

    def test_geometry_and_adapter_must_be_paired_before_initialization(self):
        for kwargs in ({"geometry": {}}, {"adapted": {}}):
            with self.subTest(kwargs=kwargs), \
                    patch.object(core, "solve_triangle_saturation", side_effect=AssertionError("must not initialize")) as call:
                with self.assertRaises(AssertionError):
                    core.solve_fresh_nogood(self.raw, step_limit=12, **kwargs)
                self.assertEqual(call.call_count, 0)

    def test_raw_input_and_cross_stage_snapshots_are_not_aliased(self):
        raw = deepcopy(self.raw)
        original = deepcopy(raw)
        result = core.solve_fresh_nogood(raw, step_limit=12)
        self.assertEqual(raw, original)
        result["first_step"]["commitments_after"]["A"] = 4
        self.assertEqual(result["chain"]["seed_step"]["commitments_after"], {"A": 1})
        raw["sides"].append("outside")
        self.assertEqual(result["base"]["scope"]["original_input"], original)
        result["probes"][0]["base"]["document"]["sides"].append("probe-only")
        self.assertEqual(result["base"]["document"]["sides"], original["sides"])

    def test_every_small_graph_preserves_raw_solutions_and_all_actual_committed_prefixes(self):
        # Exhaust exactly the 11 labeled simple graphs with 1..3 vertices.
        # Enumerations run after production and never influence any decision.
        graph_count, checked_assignments = 0, 0
        for n in range(1, 4):
            sides = ["v" + str(i) for i in range(n)]
            possible = list(combinations(sides, 2))
            for mask in range(1 << len(possible)):
                raw = make_document(sides, [edge for i, edge in enumerate(possible) if mask & (1 << i)])
                result = core.solve_fresh_nogood(raw, step_limit=4 * n)
                graph_count += 1
                self.assertEqual(result["chain"]["stop_reason"], "solved")
                for assignment in legal_assignments(raw):
                    checked_assignments += 1
                    self.assertTrue(matrix_contains(result["closure"]["closure"]["relations"], sides, assignment))
                actual_events = ([result["first_step"]] if result["first_step"]["kind"] != "terminal" else [])
                actual_events += result["chain"]["events"]
                for event in actual_events:
                    assignments = retained_assignments(raw, event["commitments_after"])
                    self.assertGreater(len(assignments), 0)
                    for assignment in assignments:
                        checked_assignments += 1
                        self.assertTrue(matrix_contains(event["after"]["closure"]["relations"], sides, assignment))
        self.assertEqual(graph_count, 11)
        self.assertGreater(checked_assignments, 0)

    def test_real_geometry_is_freshly_adapted_and_initial_history_remains_empty(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "fresh-horizontal", "document": drawing}])[0]
        self.assertEqual(exported["status"], "geometry_ok")
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        before = deepcopy((geometry, adapted))
        result = core.solve_fresh_nogood(adapted["contact_document"], geometry=geometry,
                                         adapted=adapted, step_limit=12)
        self.assertEqual(result["chain"]["stop_reason"], "solved")
        self.assertEqual(result["base"]["scope"]["prefix"]["run"]["events"], [])
        self.assertEqual(result["first_step"]["selection"]["schedule"], "mother-peer-with-frame-only-fallback-v1")
        self.assertEqual((geometry, adapted), before)

    def test_production_uses_no_exact_oracle_or_nonzero_old_solver_run(self):
        forbidden = {"solve_exact", "verify_exact_result", "solve_owned_triangle_saturation", "solve_low_color"}
        original = core.solve_triangle_saturation
        calls = []
        def initialization_only(*args, **kwargs):
            """Reject any attempt to obtain future decisions from the old solver."""
            self.assertEqual((kwargs["decision_limit"], kwargs["probe_limit"]), (0, 0))
            calls.append(True)
            return original(*args, **kwargs)
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                             side_effect=AssertionError("forbidden " + attribute)))
            stack.enter_context(patch.object(core, "solve_triangle_saturation", side_effect=initialization_only))
            result = core.solve_fresh_nogood(self.raw, step_limit=12)
        self.assertEqual(calls, [True])
        self.assertFalse(result["oracle_feedback_to_producer"])
        self.assertFalse(result["old_colors_read"])


if __name__ == "__main__":
    unittest.main()
