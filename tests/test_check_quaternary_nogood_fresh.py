"""Attack fresh initialization, bounded pair coverage and whole-path provenance."""

from contextlib import ExitStack
from copy import deepcopy
import sys
import unittest
from unittest.mock import patch

from scripts import check_quaternary_nogood_fresh as checker
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_fresh as producer
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_global_restart import export_geometries
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document


def resign_scope(scope):
    """An adversary may recompute public hashes, so mathematics must still bind."""
    scope["scope_sha256"] = history._digest({key: value for key, value in scope.items()
                                           if key != "scope_sha256"})
    return scope


class FreshNogoodCheckTests(unittest.TestCase):
    """Generate abstract controls once; no exact oracle or graph-family claim."""

    @classmethod
    def setUpClass(cls):
        """The learned-positive joined-K4 fixture is not claimed plane-realizable."""
        cls.raw = {"sides": ["A", "B", "C", "D"], "lines": []}
        cls.record = producer.solve_fresh_nogood(cls.raw, step_limit=4)
        cls.limited = producer.solve_fresh_nogood(cls.raw, step_limit=0)
        cls.positive_raw = raw_saturation_trial_document()
        cls.positive = producer.solve_fresh_nogood(cls.positive_raw, step_limit=0)
        cls.conflict_raw = {"sides": ["A", "B"], "anchors": {"A": 1, "B": 1},
                            "lines": [{"id": "ab", "left": "A", "right": "B", "kind": "separator"}]}
        cls.conflict = producer.solve_fresh_nogood(cls.conflict_raw, step_limit=4)
        cls.solved_raw = {"sides": ["A"], "lines": [], "anchors": {"A": 1}}
        cls.solved = producer.solve_fresh_nogood(cls.solved_raw, step_limit=0)

    def check(self, record=None, raw=None, **kwargs):
        """Use independently supplied raw input instead of trusting its stored copy."""
        return checker.audit_fresh_nogood(self.record if record is None else record,
                                          self.raw if raw is None else raw, **kwargs)

    def test_complete_fresh_path_counts_first_event_and_full_chain(self):
        checked = self.check()
        self.assertTrue(checked["passed"])
        self.assertEqual((checked["initial_status"], checked["final_status"]), ("underdetermined", "solved"))
        self.assertEqual((checked["new_events"], checked["new_commits"], checked["new_rejections"]), (4, 4, 0))
        scope = self.record["base"]["scope"]
        self.assertEqual(scope["source_envelope_sha256"], history._digest(scope["prefix"]))
        self.assertEqual((scope["event_count"], scope["commitments"], scope["assumptions"]), (0, {}, {}))
        run = scope["prefix"]["run"]
        self.assertEqual((run["decision_limit"], run["probe_limit"], run["events"]), (0, 0, []))
        self.assertEqual(len(run["phases"]), 1)

    def test_zero_chain_budget_still_records_the_fresh_first_event(self):
        checked = self.check(self.limited)
        self.assertEqual((checked["new_events"], checked["new_commits"]), (1, 1))
        self.assertEqual(checked["first_step_kind"], "commit")
        self.assertEqual(checked["stop_reason"], "step-limit-exhausted")
        self.assertEqual(checked["final_status"], "underdetermined")
        self.assertEqual(self.limited["chain"]["events"], [])

    def test_all_selected_pairs_have_ordered_evidence_and_exact_learned_filter(self):
        checked = self.check(self.positive, self.positive_raw)
        self.assertGreater(checked["learned"], 0)
        self.assertEqual(checked["pair_probes"], 32)
        self.assertEqual(checked["pair_probes"], checked["learned"] + checked["inconclusive"])
        self.assertEqual([p["pair"] for p in self.positive["probes"]], self.positive["selection"]["pairs"])
        self.assertEqual(self.positive["closure"]["records"],
                         [p for p in self.positive["probes"] if p["status"] == "learned"])

    def test_capped_pair_census_is_not_silently_shortened_reordered_or_expanded(self):
        self.assertEqual(self.record["selection"]["available_pairs"], 48)
        self.assertTrue(self.record["selection"]["truncated"])
        self.assertEqual(len(self.record["selection"]["pairs"]), 32)
        for mutation in ("drop", "reorder", "duplicate", "target", "available", "truncated", "selected"):
            bad = deepcopy(self.record)
            if mutation == "drop":
                bad["selection"]["pairs"].pop()
                bad["probes"].pop()
            elif mutation == "reorder":
                bad["selection"]["pairs"].reverse()
                bad["probes"].reverse()
            elif mutation == "duplicate":
                bad["probes"].append(deepcopy(bad["probes"][0]))
            elif mutation == "target":
                bad["probes"][0]["pair"][0][1] = 4
            elif mutation == "available":
                bad["selection"]["available_pairs"] = 32
            elif mutation == "truncated":
                bad["selection"]["truncated"] = False
            else:
                bad["selection"]["next_side"] = "B"
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_probe_status_forgery_or_different_base_cannot_authorize_learning(self):
        for mutation in ("status", "base", "trial"):
            bad = deepcopy(self.record)
            probe = bad["probes"][0]
            if mutation == "status":
                probe["status"] = "learned"
            elif mutation == "base":
                probe["base"]["outcome"]["domains"][0] = [1]
            else:
                probe["trial_document"]["anchors"]["A"] = 4
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_learning_filter_cannot_omit_duplicate_or_include_an_inconclusive_probe(self):
        for mutation in ("drop", "duplicate", "inconclusive"):
            raw = self.raw if mutation == "inconclusive" else self.positive_raw
            bad = deepcopy(self.record if mutation == "inconclusive" else self.positive)
            if mutation == "drop":
                bad["closure"]["records"].pop()
            elif mutation == "duplicate":
                bad["closure"]["records"].append(deepcopy(bad["closure"]["records"][0]))
            else:
                bad["closure"]["records"].append(deepcopy(bad["probes"][0]))
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad, raw)

    def test_a_truncated_future_source_cannot_impersonate_fresh_initialization(self):
        full = solve_triangle_saturation(self.raw)
        self.assertTrue(full["run"]["events"])
        for count in (0, 1):
            bad = deepcopy(self.record)
            bad["base"] = history.prepare_history_base(history.make_history_scope(self.raw, full, count))
            with self.subTest(count=count), self.assertRaises(AssertionError):
                self.check(bad)
        # Even with valid zero counters, a source digest referring to a future
        # body is unacceptable; recomputing the outer scope hash cannot fix it.
        bad = deepcopy(self.record)
        scope = bad["base"]["scope"]
        scope["source_envelope_sha256"] = history._digest(full)
        resign_scope(scope)
        with self.assertRaisesRegex(AssertionError, "complete zero-event envelope"):
            self.check(bad)

    def test_zero_initialization_metadata_and_declared_actual_premises_are_bound(self):
        for mutation in ("decision_budget", "probe_budget", "commitment", "assumption", "phase", "counter"):
            bad = deepcopy(self.record)
            scope = bad["base"]["scope"]
            run = scope["prefix"]["run"]
            if mutation == "decision_budget":
                run["decision_limit"] = 1
                run["reason"] = "probe-limit-exhausted"
            elif mutation == "probe_budget":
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
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_external_raw_constraints_are_full_content_not_hash_labels(self):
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
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(raw=raw)

    def test_first_event_and_chain_are_bound_to_the_entire_actual_predecessor(self):
        for mutation in ("parent", "seed", "budget", "drop_first", "commitment"):
            bad = deepcopy(self.record)
            if mutation == "parent":
                bad["first_step"]["parent"]["domains"][0] = [1]
            elif mutation == "seed":
                bad["chain"]["seed_step"]["literal"] = ["A", 4]
            elif mutation == "budget":
                bad["chain"]["step_limit"] = 3
            elif mutation == "drop_first":
                bad["first_step"] = None
            else:
                bad["chain"]["events"][1]["commitments_before"] = {"A": 1}
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_initial_conflict_is_preserved_without_fake_nogoods_or_events(self):
        checked = self.check(self.conflict, self.conflict_raw)
        self.assertTrue(checked["passed"])  # Evidence integrity, not a coloring success.
        self.assertEqual((checked["initial_status"], checked["final_status"]), ("conflict", "conflict"))
        self.assertEqual((checked["new_events"], checked["pair_probes"]), (0, 0))
        self.assertEqual(checked["stop_reason"], "initial-conflict")
        self.assertEqual(self.conflict["selection"], {"next_side": None, "selection": None,
                         "available_pairs": 0, "truncated": False, "pairs": []})
        for field in ("closure", "first_step", "chain"):
            bad = deepcopy(self.conflict)
            bad[field] = deepcopy(self.record[field])
            with self.subTest(field=field), self.assertRaises(AssertionError):
                self.check(bad, self.conflict_raw)

    def test_initial_solved_state_keeps_normal_terminal_evidence(self):
        checked = self.check(self.solved, self.solved_raw)
        self.assertEqual(checked["final_status"], "solved")
        self.assertEqual(checked["first_step_kind"], "terminal")
        self.assertEqual((checked["new_events"], checked["pair_probes"]), (0, 0))
        self.assertIsNotNone(self.solved["closure"])
        self.assertIsNotNone(self.solved["chain"])

    def test_real_geometry_and_adapter_are_bound_to_the_external_source(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "fresh-check-horizontal", "document": drawing}])[0]
        self.assertEqual(exported["status"], "geometry_ok")
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        raw = adapted["contact_document"]
        record = producer.solve_fresh_nogood(raw, geometry=geometry, adapted=adapted, step_limit=0)
        self.assertTrue(self.check(record, raw, geometry=geometry, adapted=adapted)["passed"])
        with self.assertRaises(AssertionError):
            self.check(record, raw)
        with self.assertRaises(AssertionError):
            self.check(record, raw, geometry=geometry)
        changed = deepcopy(adapted)
        changed["contact_document"]["lines"][0]["id"] = "different"
        with self.assertRaises(AssertionError):
            self.check(record, raw, geometry=geometry, adapted=changed)

    def test_strict_schema_boolean_integer_float_and_cycles(self):
        for mutation in ("version", "extra", "missing", "bool", "float", "negative", "oracle", "archive", "cycle"):
            bad = deepcopy(self.record)
            if mutation == "version":
                bad["version"] = "other"
            elif mutation == "extra":
                bad["unproved"] = True
            elif mutation == "missing":
                del bad["probes"]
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
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_replay_calls_no_initialization_selection_probe_producer_or_oracle(self):
        forbidden = {"solve_fresh_nogood", "select_pairs", "continue_low_color_chain", "take_low_color_step",
                     "solve_triangle_saturation", "solve_saturation_contacts", "solve_exact", "verify_exact_result",
                     "relation_closure", "compose", "transpose", "close_matrix", "propagate_owned_contacts",
                     "propagate_saturation_contacts", "propagate_diamond_contacts", "propagate_wheel_contacts",
                     "propagate_contacts", "find_triangle_saturations", "find_triangle_saturations_prefilter",
                     "find_conditional_diamonds", "learn_odd_cycle_equalities", "learn_logical_inequalities",
                     "make_history_scope", "probe_history_pair", "prepare_history_base", "propagate_history_nogoods"}
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                side_effect=AssertionError("forbidden " + attribute)))
            for record, raw in ((self.record, self.raw), (self.positive, self.positive_raw),
                                (self.conflict, self.conflict_raw)):
                checked = self.check(record, raw)
                self.assertTrue(checked["passed"])
                self.assertEqual((checked["producer_calls"], checked["oracle_calls"]), (0, 0))

    def test_saved_input_and_nested_evidence_remain_unchanged(self):
        before = deepcopy(self.positive)
        self.check(self.positive, self.positive_raw)
        self.assertEqual(self.positive, before)


if __name__ == "__main__":
    unittest.main()
