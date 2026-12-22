"""Verify a single intervention with shared raw initialization and later policy."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import combinations
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_ablation as core
from scripts.quaternary_nogood_fresh import solve_fresh_nogood
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.validate_global_restart import export_geometries
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document
from tests.test_quaternary_nogood_chain import matrix_contains, retained_assignments
from tests.test_quaternary_scoped_nogoods import legal_assignments, make_document


def without_ablation_labels(record):
    """Compare full evidence, excluding only the new envelope identity fields."""
    return {key: value for key, value in record.items() if key not in ("mode", "version")}


class NogoodAblationTests(unittest.TestCase):
    """Finite controls test implementation; none establishes general completeness."""

    @classmethod
    def setUpClass(cls):
        """Keep controls raw: no prior decisions or derived restrictions."""
        cls.raw = make_document(["A", "B", "C", "D"])
        cls.solved = make_document(["A"], anchors={"A": 1})
        cls.conflict = make_document(["A", "B"], [("A", "B")], anchors={"A": 1, "B": 1})

    def test_on_is_fully_equivalent_to_frozen_fresh_except_envelope_labels(self):
        # The positive abstract fixture exercises actual learned records, but
        # is not asserted to be a realizable plane-map or independent family.
        # Zero continuation budget still retains the separately executed
        # first actual decision. Avoid repeating a costly positive-fixture
        # continuation; ordinary and geometric controls cover full chains.
        cases = ((self.raw, 4), (self.solved, 4), (self.conflict, 4),
                 (raw_saturation_trial_document(), 0))
        for raw, step_limit in cases:
            with self.subTest(sides=len(raw["sides"]), anchors=raw.get("anchors")):
                old = solve_fresh_nogood(raw, step_limit=step_limit)
                new = core.solve_ablation(raw, step_limit=step_limit, mode="on")
                self.assertNotEqual(old["version"], new["version"])
                self.assertEqual(new["mode"], "on")
                self.assertEqual(without_ablation_labels(old), without_ablation_labels(new))

    def test_off_never_calls_pair_producer_and_retains_full_capped_census(self):
        with patch.object(history, "probe_history_pair", side_effect=AssertionError("off pair probe")) as probe:
            result = core.solve_ablation(self.raw, step_limit=4, mode="off")
        self.assertEqual(probe.call_count, 0)
        self.assertEqual(result["probes"], [])
        self.assertEqual(result["closure"]["records"], [])
        self.assertEqual(result["selection"]["available_pairs"], 48)
        self.assertTrue(result["selection"]["truncated"])
        self.assertEqual(len(result["selection"]["pairs"]), 32)
        self.assertEqual(result["chain"]["stop_reason"], "solved")

    def test_both_modes_share_zero_initialization_arguments_and_pair_selection(self):
        outputs, initialization_calls, selection_inputs = [], [], []
        for mode in ("on", "off"):
            with patch.object(core, "solve_triangle_saturation", wraps=core.solve_triangle_saturation) as initialize, \
                    patch.object(core, "select_pairs", wraps=core.select_pairs) as select, \
                    patch("scripts.quaternary_triangle_saturation_low_color._select_side",
                          side_effect=AssertionError("future color during initialization")):
                outputs.append(core.solve_ablation(self.raw, step_limit=0, mode=mode))
            self.assertEqual((initialize.call_count, select.call_count), (1, 1))
            initialization_calls.append(initialize.call_args)
            selection_inputs.append(select.call_args.args[0])
        self.assertEqual(initialization_calls[0], initialization_calls[1])
        self.assertEqual(initialization_calls[0].kwargs,
                         {"geometry": None, "decision_limit": 0, "probe_limit": 0})
        self.assertEqual(selection_inputs[0], selection_inputs[1])
        self.assertEqual(outputs[0]["base"], outputs[1]["base"])
        self.assertEqual(outputs[0]["selection"], outputs[1]["selection"])
        for output in outputs:
            scope = output["base"]["scope"]
            self.assertEqual((scope["event_count"], scope["commitments"], scope["assumptions"]), (0, {}, {}))
            self.assertEqual(scope["source_envelope_sha256"], history._digest(scope["prefix"]))
            self.assertEqual(scope["prefix"]["run"]["events"], [])

    def test_no_learned_pair_means_all_later_evidence_matches_between_modes(self):
        on = core.solve_ablation(self.raw, step_limit=4, mode="on")
        off = core.solve_ablation(self.raw, step_limit=4, mode="off")
        self.assertEqual(on["closure"]["records"], [])
        for field in ("closure", "first_step", "chain", "step_limit"):
            self.assertEqual(on[field], off[field], field)

    def test_off_does_not_inherit_learned_records_from_a_previous_on_run(self):
        raw = raw_saturation_trial_document()
        on = core.solve_ablation(raw, step_limit=0, mode="on")
        self.assertGreater(len(on["closure"]["records"]), 0)
        with patch.object(history, "probe_history_pair", side_effect=AssertionError("off pair probe")):
            off = core.solve_ablation(raw, step_limit=0, mode="off")
        self.assertEqual(on["base"], off["base"])
        self.assertEqual(on["selection"], off["selection"])
        self.assertEqual(off["probes"], [])
        self.assertEqual(off["closure"]["records"], [])

    def test_zero_chain_budget_keeps_separate_first_step_in_both_modes(self):
        for mode in ("on", "off"):
            with self.subTest(mode=mode):
                result = core.solve_ablation(self.raw, step_limit=0, mode=mode)
                self.assertEqual((result["first_step"]["kind"], result["first_step"]["literal"]), ("commit", ["A", 1]))
                self.assertEqual(result["chain"]["events"], [])
                self.assertEqual(result["chain"]["initial_state"]["commitments"], {"A": 1})
                self.assertEqual(result["chain"]["stop_reason"], "step-limit-exhausted")

    def test_initial_conflict_never_fabricates_later_probes_closure_or_events(self):
        for mode in ("on", "off"):
            with self.subTest(mode=mode), \
                    patch.object(core, "take_low_color_step", side_effect=AssertionError("conflict step")), \
                    patch.object(core, "continue_low_color_chain", side_effect=AssertionError("conflict chain")), \
                    patch.object(history, "propagate_history_nogoods", side_effect=AssertionError("conflict closure")), \
                    patch.object(history, "probe_history_pair", side_effect=AssertionError("conflict probe")):
                result = core.solve_ablation(self.conflict, step_limit=4, mode=mode)
            self.assertEqual(result["base"]["outcome"]["status"], "conflict")
            self.assertEqual(result["probes"], [])
            self.assertEqual(result["selection"]["pairs"], [])
            self.assertTrue(all(result[field] is None for field in ("closure", "first_step", "chain")))

    def test_initial_solved_preserves_terminal_evidence_in_both_modes(self):
        for mode in ("on", "off"):
            with self.subTest(mode=mode), \
                    patch.object(history, "probe_history_pair", side_effect=AssertionError("solved probe")):
                result = core.solve_ablation(self.solved, step_limit=0, mode=mode)
            self.assertEqual(result["base"]["outcome"]["status"], "solved")
            self.assertEqual(result["probes"], [])
            self.assertEqual(result["closure"]["records"], [])
            self.assertEqual(result["first_step"]["kind"], "terminal")
            self.assertEqual(result["chain"]["events"], [])
            self.assertEqual(result["chain"]["stop_reason"], "solved")

    def test_invalid_mode_budget_or_derived_input_is_rejected_before_initialization(self):
        cases = [({"mode": value, "step_limit": 0}, self.raw)
                 for value in (None, True, 0, "ON", "", ["off"])]
        cases += [({"mode": "on", "step_limit": value}, self.raw)
                  for value in (True, -1, 1.0, None, "12")]
        for field, value in (("states", {"A": "1111"}), ("equal_names", [["A", "B"]]), ("different_names", [])):
            raw = deepcopy(self.raw)
            raw[field] = value
            cases.append(({"mode": "off", "step_limit": 0}, raw))
        for kwargs, raw in cases:
            with self.subTest(kwargs=kwargs, raw=raw), \
                    patch.object(core, "solve_triangle_saturation", side_effect=AssertionError("must not initialize")) as call:
                with self.assertRaises(AssertionError):
                    core.solve_ablation(raw, **kwargs)
                self.assertEqual(call.call_count, 0)

    def test_geometry_is_shared_and_on_matches_frozen_geometric_policy(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "ablation-horizontal", "document": drawing}])[0]
        self.assertEqual(exported["status"], "geometry_ok")
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        raw = adapted["contact_document"]
        before = deepcopy((raw, geometry, adapted))
        old = solve_fresh_nogood(raw, geometry=geometry, adapted=adapted, step_limit=4)
        on = core.solve_ablation(raw, geometry=geometry, adapted=adapted, step_limit=4, mode="on")
        off = core.solve_ablation(raw, geometry=geometry, adapted=adapted, step_limit=4, mode="off")
        self.assertEqual(without_ablation_labels(old), without_ablation_labels(on))
        self.assertEqual(on["base"], off["base"])
        self.assertEqual(on["selection"], off["selection"])
        self.assertEqual((raw, geometry, adapted), before)
        for kwargs in ({"geometry": geometry}, {"adapted": adapted}):
            with self.assertRaises(AssertionError):
                core.solve_ablation(raw, step_limit=4, mode="off", **kwargs)

    def test_raw_and_cross_stage_evidence_remain_unaliased(self):
        for mode in ("on", "off"):
            raw, before = deepcopy(self.raw), deepcopy(self.raw)
            result = core.solve_ablation(raw, step_limit=4, mode=mode)
            self.assertEqual(raw, before)
            result["first_step"]["commitments_after"]["A"] = 4
            self.assertEqual(result["chain"]["seed_step"]["commitments_after"], {"A": 1})
            raw["sides"].append("outside")
            self.assertEqual(result["base"]["scope"]["original_input"], before)

    def test_both_production_modes_are_isolated_from_exact_oracle_and_future_old_runs(self):
        forbidden = {"solve_exact", "verify_exact_result", "solve_owned_triangle_saturation", "solve_low_color",
                     "solve_fresh_nogood"}
        original = core.solve_triangle_saturation
        calls = []
        def initialization_only(*args, **kwargs):
            """Reject old future-event generation before any output exists."""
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
            for mode in ("on", "off"):
                result = core.solve_ablation(self.raw, step_limit=4, mode=mode)
                self.assertFalse(result["oracle_feedback_to_producer"])
                self.assertFalse(result["old_colors_read"])
        self.assertEqual(calls, [True, True])

    def test_all_small_graph_solutions_survive_closure_and_every_actual_prefix(self):
        # Exactly 11 labeled simple graphs with n=1..3; no isomorphism or
        # color quotient. Enumerate only after producing both complete arms.
        graphs, checked_assignments = 0, 0
        for n in range(1, 4):
            sides = ["v" + str(i) for i in range(n)]
            possible = list(combinations(sides, 2))
            for mask in range(1 << len(possible)):
                raw = make_document(sides, [edge for i, edge in enumerate(possible) if mask & (1 << i)])
                outputs = [core.solve_ablation(raw, step_limit=4 * n, mode=mode) for mode in ("on", "off")]
                graphs += 1
                for result in outputs:
                    self.assertEqual(result["chain"]["stop_reason"], "solved")
                    for assignment in legal_assignments(raw):
                        checked_assignments += 1
                        self.assertTrue(matrix_contains(result["closure"]["closure"]["relations"], sides, assignment))
                    events = ([result["first_step"]] if result["first_step"]["kind"] != "terminal" else [])
                    events += result["chain"]["events"]
                    for event in events:
                        assignments = retained_assignments(raw, event["commitments_after"])
                        self.assertGreater(len(assignments), 0)
                        for assignment in assignments:
                            checked_assignments += 1
                            self.assertTrue(matrix_contains(event["after"]["closure"]["relations"], sides, assignment))
        self.assertEqual(graphs, 11)
        self.assertGreater(checked_assignments, 0)


if __name__ == "__main__":
    unittest.main()
