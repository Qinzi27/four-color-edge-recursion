"""Attack mode claims, common census and complete independent path replay."""

from contextlib import ExitStack
from copy import deepcopy
import sys
import unittest
from unittest.mock import patch

from scripts import check_quaternary_nogood_ablation as checker
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_ablation as producer
from scripts.check_quaternary_nogood_fresh import audit_fresh_nogood
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.quaternary_nogood_fresh import solve_fresh_nogood
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_global_restart import export_geometries
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document
from tests.test_check_quaternary_nogood_fresh import resign_scope


class NogoodAblationCheckTests(unittest.TestCase):
    """Use independent external raw constraints; digests alone cannot bind them."""

    @classmethod
    def setUpClass(cls):
        """Create all saved evidence before adversarial replay patches are active."""
        cls.raw = {"sides": ["A", "B", "C", "D"], "lines": []}
        cls.records = {mode: producer.solve_ablation(cls.raw, step_limit=4, mode=mode)
                       for mode in ("on", "off")}
        cls.positive_raw = raw_saturation_trial_document()
        cls.positive = {mode: producer.solve_ablation(cls.positive_raw, step_limit=0, mode=mode)
                        for mode in ("on", "off")}
        cls.conflict_raw = {"sides": ["A", "B"], "anchors": {"A": 1, "B": 1},
                            "lines": [{"id": "ab", "left": "A", "right": "B", "kind": "separator"}]}
        cls.conflicts = {mode: producer.solve_ablation(cls.conflict_raw, step_limit=4, mode=mode)
                         for mode in ("on", "off")}
        cls.solved_raw = {"sides": ["A"], "lines": [], "anchors": {"A": 1}}
        cls.solved = {mode: producer.solve_ablation(cls.solved_raw, step_limit=0, mode=mode)
                      for mode in ("on", "off")}

    def check(self, record, raw=None, **kwargs):
        """Require the raw document supplied outside the stored evidence."""
        return checker.audit_ablation(record, self.raw if raw is None else raw, **kwargs)

    def test_both_summary_schemas_preserve_fresh_fields_and_count_full_actual_path(self):
        old = audit_fresh_nogood(solve_fresh_nogood(self.raw, step_limit=4), self.raw)
        for mode, record in self.records.items():
            checked = self.check(record)
            self.assertEqual(set(checked), set(old) | {"mode"})
            self.assertEqual(checked["mode"], mode)
            self.assertEqual((checked["initial_status"], checked["final_status"]), ("underdetermined", "solved"))
            self.assertEqual((checked["new_events"], checked["new_commits"], checked["new_rejections"]), (4, 4, 0))
            self.assertEqual(checked["pair_probes"], 32 if mode == "on" else 0)
            self.assertTrue(checked["truncated"])
            self.assertEqual((checked["producer_calls"], checked["oracle_calls"]), (0, 0))
            if mode == "on":
                self.assertEqual({key: value for key, value in checked.items() if key != "mode"}, old)

    def test_on_requires_every_probe_and_off_requires_none(self):
        for mode in ("on", "off"):
            bad = deepcopy(self.records[mode])
            if mode == "on":
                bad["probes"].pop()
            else:
                bad["probes"].append(deepcopy(self.records["on"]["probes"][0]))
            with self.subTest(mode=mode), self.assertRaisesRegex(AssertionError, "probe coverage"):
                self.check(bad)
        # Merely relabeling an otherwise nonempty census is not a valid arm.
        for mode in ("on", "off"):
            bad = deepcopy(self.records[mode])
            bad["mode"] = "off" if mode == "on" else "on"
            with self.subTest(relabel=mode), self.assertRaisesRegex(AssertionError, "probe coverage"):
                self.check(bad)

    def test_both_modes_bind_complete_ordered_capped_census(self):
        for mode in ("on", "off"):
            for mutation in ("drop", "reverse", "available", "truncated", "selected", "schedule", "empty"):
                bad = deepcopy(self.records[mode])
                selection = bad["selection"]
                if mutation == "drop":
                    selection["pairs"].pop()
                    if bad["probes"]:
                        bad["probes"].pop()
                elif mutation == "reverse":
                    selection["pairs"].reverse()
                    bad["probes"].reverse()
                elif mutation == "available":
                    selection["available_pairs"] = 32
                elif mutation == "truncated":
                    selection["truncated"] = False
                elif mutation == "selected":
                    selection["next_side"] = "B"
                elif mutation == "schedule":
                    selection["selection"]["side_id"] = "B"
                else:
                    bad["selection"] = {"next_side": None, "selection": None, "available_pairs": 0,
                                        "truncated": False, "pairs": []}
                    bad["probes"] = []
                with self.subTest(mode=mode, mutation=mutation), self.assertRaises(AssertionError):
                    self.check(bad)

    def test_on_probe_status_target_trial_and_initial_base_are_verified(self):
        for mutation in ("status", "target", "base", "trial", "duplicate"):
            bad = deepcopy(self.records["on"])
            probe = bad["probes"][0]
            if mutation == "status":
                probe["status"] = "learned"
            elif mutation == "target":
                probe["pair"][0][1] = 4
            elif mutation == "base":
                probe["base"]["outcome"]["domains"][0] = [1]
            elif mutation == "trial":
                probe["trial_document"]["anchors"]["A"] = 4
            else:
                bad["probes"].append(deepcopy(probe))
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_learned_filter_cannot_omit_duplicate_or_inherit_records(self):
        self.assertGreater(len(self.positive["on"]["closure"]["records"]), 0)
        for mode, mutation in (("on", "drop"), ("on", "duplicate"), ("off", "inherit")):
            bad = deepcopy(self.positive[mode])
            if mutation == "drop":
                bad["closure"]["records"].pop()
            elif mutation == "duplicate":
                bad["closure"]["records"].append(deepcopy(bad["closure"]["records"][0]))
            else:
                bad["closure"]["records"] = deepcopy(self.positive["on"]["closure"]["records"])
            with self.subTest(mode=mode, mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad, self.positive_raw)
        bad = deepcopy(self.records["on"])
        bad["closure"]["records"].append(deepcopy(bad["probes"][0]))
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_future_source_cannot_impersonate_zero_initialization_in_either_arm(self):
        future = solve_triangle_saturation(self.raw)
        self.assertTrue(future["run"]["events"])
        for mode in ("on", "off"):
            for count in (0, 1):
                bad = deepcopy(self.records[mode])
                bad["base"] = history.prepare_history_base(history.make_history_scope(self.raw, future, count))
                with self.subTest(mode=mode, count=count), self.assertRaises(AssertionError):
                    self.check(bad)
            bad = deepcopy(self.records[mode])
            scope = bad["base"]["scope"]
            scope["source_envelope_sha256"] = history._digest(future)
            resign_scope(scope)
            with self.subTest(mode=mode, mutation="source digest"), self.assertRaises(AssertionError):
                self.check(bad)

    def test_zero_budgets_counters_actual_commitments_and_assumptions_are_bound(self):
        for mode in ("on", "off"):
            for mutation in ("decision", "probe", "commitment", "assumption", "phase", "counter"):
                bad = deepcopy(self.records[mode])
                scope = bad["base"]["scope"]
                run = scope["prefix"]["run"]
                if mutation == "decision":
                    run["decision_limit"] = 1
                    run["reason"] = "probe-limit-exhausted"
                elif mutation == "probe":
                    run["probe_limit"] = 1
                elif mutation == "commitment":
                    scope["commitments"] = {"A": 1}
                elif mutation == "assumption":
                    scope["assumptions"] = {"A": 1}
                elif mutation == "phase":
                    run["phases"].append(deepcopy(run["phases"][0]))
                else:
                    run["choices"] = True
                scope["source_envelope_sha256"] = history._digest(scope["prefix"])
                resign_scope(scope)
                with self.subTest(mode=mode, mutation=mutation), self.assertRaises(AssertionError):
                    self.check(bad)

    def test_external_raw_constraints_bind_full_content_in_both_arms(self):
        for mode in ("on", "off"):
            for mutation in ("order", "edge", "anchor", "states", "equalities", "inequalities"):
                raw = deepcopy(self.raw)
                if mutation == "order":
                    raw["sides"].reverse()
                elif mutation == "edge":
                    raw["lines"].append({"id": "new", "left": "A", "right": "B", "kind": "separator"})
                elif mutation == "anchor":
                    raw["anchors"] = {"A": 2}
                elif mutation == "states":
                    raw["states"] = {"A": "0111"}
                elif mutation == "equalities":
                    raw["equal_names"] = [["A", "B"]]
                else:
                    raw["different_names"] = []
                with self.subTest(mode=mode, mutation=mutation), self.assertRaises(AssertionError):
                    self.check(self.records[mode], raw)

    def test_closure_first_event_and_chain_provenance_are_bound_in_both_arms(self):
        for mode in ("on", "off"):
            for mutation in ("closure", "parent", "seed", "budget", "drop_first", "commitment"):
                bad = deepcopy(self.records[mode])
                if mutation == "closure":
                    bad["closure"]["closure"]["relations"][0][1] = 0
                elif mutation == "parent":
                    bad["first_step"]["parent"]["domains"][0] = [1]
                elif mutation == "seed":
                    bad["chain"]["seed_step"]["literal"] = ["A", 4]
                elif mutation == "budget":
                    bad["chain"]["step_limit"] = 3
                elif mutation == "drop_first":
                    bad["first_step"] = None
                else:
                    bad["chain"]["events"][1]["commitments_before"] = {"A": 1}
                with self.subTest(mode=mode, mutation=mutation), self.assertRaises(AssertionError):
                    self.check(bad)

    def test_initial_conflict_and_solved_have_mode_correct_terminal_evidence(self):
        for mode in ("on", "off"):
            conflict = self.check(self.conflicts[mode], self.conflict_raw)
            self.assertEqual((conflict["initial_status"], conflict["final_status"]), ("conflict", "conflict"))
            self.assertEqual((conflict["new_events"], conflict["pair_probes"]), (0, 0))
            self.assertEqual(conflict["stop_reason"], "initial-conflict")
            solved = self.check(self.solved[mode], self.solved_raw)
            self.assertEqual(solved["final_status"], "solved")
            self.assertEqual(solved["first_step_kind"], "terminal")
            self.assertEqual((solved["new_events"], solved["pair_probes"]), (0, 0))
            for field in ("closure", "first_step", "chain"):
                bad = deepcopy(self.conflicts[mode])
                bad[field] = deepcopy(self.records[mode][field])
                with self.subTest(mode=mode, field=field), self.assertRaises(AssertionError):
                    self.check(bad, self.conflict_raw)

    def test_geometry_and_adapter_are_external_provenance_in_both_arms(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "ablation-check-horizontal", "document": drawing}])[0]
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        raw = adapted["contact_document"]
        for mode in ("on", "off"):
            record = producer.solve_ablation(raw, geometry=geometry, adapted=adapted, step_limit=0, mode=mode)
            self.assertTrue(self.check(record, raw, geometry=geometry, adapted=adapted)["passed"])
            for kwargs in ({}, {"geometry": geometry}, {"adapted": adapted}):
                with self.subTest(mode=mode, missing=list(kwargs)), self.assertRaises(AssertionError):
                    self.check(record, raw, **kwargs)
            changed = deepcopy(adapted)
            changed["contact_document"]["lines"][0]["id"] = "different"
            with self.assertRaises(AssertionError):
                self.check(record, raw, geometry=geometry, adapted=changed)

    def test_strict_mode_schema_booleans_floats_and_cycles_are_rejected(self):
        for mode in ("on", "off"):
            for mutation in ("version", "mode", "mode_bool", "extra", "missing", "bool", "float", "negative",
                             "oracle", "archive", "cycle"):
                bad = deepcopy(self.records[mode])
                if mutation == "version":
                    bad["version"] = "quaternary-nogood-fresh-v1"
                elif mutation == "mode":
                    bad["mode"] = "ON"
                elif mutation == "mode_bool":
                    bad["mode"] = False
                elif mutation == "extra":
                    bad["unproved"] = True
                elif mutation == "missing":
                    del bad["mode"]
                elif mutation == "bool":
                    bad["step_limit"] = True
                elif mutation == "float":
                    bad["selection"]["available_pairs"] = 48.0
                elif mutation == "negative":
                    bad["step_limit"] = -1
                elif mutation == "oracle":
                    bad["oracle_feedback_to_producer"] = True
                elif mutation == "archive":
                    bad["old_colors_read"] = True
                else:
                    bad["probes"].append(bad)
                with self.subTest(mode=mode, mutation=mutation), self.assertRaises(AssertionError):
                    self.check(bad)

    def test_replay_never_calls_initialization_selection_probe_producer_or_exact_oracle(self):
        forbidden = {"solve_ablation", "solve_fresh_nogood", "select_pairs", "continue_low_color_chain",
                     "take_low_color_step", "solve_triangle_saturation", "solve_saturation_contacts", "solve_exact",
                     "verify_exact_result", "relation_closure", "compose", "transpose", "close_matrix",
                     "propagate_owned_contacts", "propagate_saturation_contacts", "propagate_diamond_contacts",
                     "propagate_wheel_contacts", "propagate_contacts", "find_triangle_saturations",
                     "find_triangle_saturations_prefilter", "find_conditional_diamonds", "learn_odd_cycle_equalities",
                     "learn_logical_inequalities", "make_history_scope", "probe_history_pair", "prepare_history_base",
                     "propagate_history_nogoods"}
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                side_effect=AssertionError("forbidden " + attribute)))
            for records, raw in ((self.records, self.raw), (self.positive, self.positive_raw),
                                 (self.conflicts, self.conflict_raw), (self.solved, self.solved_raw)):
                for mode, record in records.items():
                    with self.subTest(mode=mode, sides=len(raw["sides"])):
                        checked = self.check(record, raw)
                        self.assertTrue(checked["passed"])
                        self.assertEqual((checked["producer_calls"], checked["oracle_calls"]), (0, 0))

    def test_saved_records_and_external_inputs_remain_unchanged(self):
        for mode in ("on", "off"):
            before = deepcopy((self.positive[mode], self.positive_raw))
            self.check(self.positive[mode], self.positive_raw)
            self.assertEqual((self.positive[mode], self.positive_raw), before)


if __name__ == "__main__":
    unittest.main()
