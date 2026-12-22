"""Check raw-prefix proof binding, conditional isolation and relation integration."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import product
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_history_nogoods as history
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_global_restart import export_geometries
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document
from tests.test_quaternary_scoped_nogoods import bipyramid_document, make_document


def resign(scope):
    """Simulate an adversary who can recompute hashes after changing evidence."""
    scope["scope_sha256"] = history._digest({k: v for k, v in scope.items()
                                          if k != "scope_sha256"})
    return scope


class HistoryNogoodTests(unittest.TestCase):
    """Abstract rejection controls are separate from the genuine drawing fixture."""

    @classmethod
    def setUpClass(cls):
        """Produce reusable evidence once; individual tests only copy or replay it."""
        cls.raw = raw_saturation_trial_document()
        cls.envelope = solve_triangle_saturation(cls.raw)
        cls.scope = history.make_history_scope(cls.raw, cls.envelope, 0)
        cls.base = history.prepare_history_base(cls.scope)
        cls.pair = [["P", 1], ["T", 1]]
        cls.record = history.probe_history_pair(cls.base, cls.pair)
        cls.closed = history.propagate_history_nogoods(cls.base, [cls.record])
        cls.after_reject = history.make_history_scope(cls.raw, cls.envelope, 1)
        cls.after_commit = history.make_history_scope(cls.raw, cls.envelope, 2)
        cls.small = make_document(["A", "B", "C"], [("A", "B")])
        cls.small_envelope = solve_triangle_saturation(cls.small)
        cls.small_scope = history.make_history_scope(cls.small, cls.small_envelope, 0)
        cls.small_base = history.prepare_history_base(cls.small_scope)
        cls.supported = history.probe_history_pair(cls.small_base, [["A", 1], ["B", 2]])

    def test_prefix_cut_has_no_future_events_or_committed_colors(self):
        run = self.scope["prefix"]["run"]
        self.assertEqual((run["events"], run["final_phase"], run["probe_limit"]), ([], 0, 0))
        self.assertEqual(len(run["phases"]), 1)
        self.assertEqual(self.scope["commitments"], {})
        self.assertNotIn("P", self.base["document"]["anchors"])
        self.assertIsNone(run["colors"])
        self.assertEqual(run["reason"], "probe-limit-exhausted")
        self.assertEqual(self.scope["source_envelope_sha256"], history._digest(self.envelope))

    def test_rejected_trial_becomes_only_certified_domain_restriction(self):
        base = history.prepare_history_base(self.after_reject)
        self.assertEqual(base["document"]["states"], {"P": "0111"})
        self.assertEqual(base["document"]["anchors"], {"H": 1, "J": 1})
        self.assertEqual(self.after_reject["commitments"], {})
        self.assertEqual(self.after_reject["prefix"]["run"]["final_phase"], 2)
        self.assertNotEqual(self.after_reject["prefix"]["run"]["final_phase"],
                            self.envelope["run"]["events"][0]["trial_phase"])

    def test_actual_commitments_come_from_commit_events_only(self):
        self.assertEqual(self.after_commit["commitments"], {"P": 2})
        self.assertEqual(history.prepare_history_base(self.after_commit)["document"]["anchors"],
                         {"H": 1, "J": 1, "P": 2})
        with self.assertRaises(AssertionError):
            history.verify_history_probe(self.record, self.after_commit)

    def test_full_terminal_prefix_preserves_terminal_status(self):
        scope = history.make_history_scope(self.raw, self.envelope, len(self.envelope["run"]["events"]))
        self.assertEqual(scope["prefix"]["run"]["status"], "solved")
        self.assertEqual(history.history_candidate_pairs(history.prepare_history_base(scope)), [])

    def test_zero_original_decision_budget_remains_distinct_from_probe_cut(self):
        envelope = solve_triangle_saturation(self.small, decision_limit=0)
        scope = history.make_history_scope(self.small, envelope, 0)
        self.assertEqual(scope["prefix"]["run"]["reason"], "decision-limit-exhausted")

    def test_structural_candidates_are_deterministic_and_do_not_read_future_choice(self):
        pairs = history.history_candidate_pairs(self.small_base)
        expected = [[[left, a], [right, b]] for left, right in (("A", "B"), ("A", "C"), ("B", "C"))
                    for a in range(1, 5) for b in range(1, 5)
                    if (left, right) != ("A", "B") or a != b]
        self.assertEqual(pairs, expected)
        self.assertIn(self.pair, history.history_candidate_pairs(self.base))

    def test_joint_refutation_and_closure_keep_original_objects_unchanged(self):
        before = deepcopy((self.raw, self.envelope, self.scope, self.base, self.record))
        self.assertEqual(self.record["status"], "learned")
        self.assertTrue(history.audit_history_nogoods(self.closed, self.scope)["passed"])
        sides = self.raw["sides"]
        i, j = sides.index("P"), sides.index("T")
        self.assertFalse(self.closed["overlay"][i][j] & 1)
        self.assertFalse(self.closed["overlay"][j][i] & 1)
        self.assertEqual((self.raw, self.envelope, self.scope, self.base, self.record), before)

    def test_independent_raw_assignments_survive_learned_pair_and_closure(self):
        # Enumerate only 4**9 unanchored assignments after producing the evidence.
        # These answers never select a pair or influence any production input.
        sides, anchors = self.raw["sides"], self.raw["anchors"]
        free = [s for s in sides if s not in anchors]
        legal = 0
        for values in product(range(1, 5), repeat=len(free)):
            assignment = {**anchors, **dict(zip(free, values))}
            if not all(assignment[e["left"]] != assignment[e["right"]] for e in self.raw["lines"]):
                continue
            legal += 1
            self.assertFalse(assignment["P"] == 1 and assignment["T"] == 1)
            for matrix in (self.closed["overlay"], self.closed["closure"]["relations"]):
                self.assertTrue(all(matrix[i][j] & (1 << (4 * (assignment[a] - 1) + assignment[b] - 1))
                                    for i, a in enumerate(sides) for j, b in enumerate(sides)))
        self.assertGreater(legal, 0)

    def test_supported_pair_is_inconclusive_and_cannot_be_learned(self):
        self.assertEqual(self.supported["status"], "inconclusive")
        with self.assertRaises(AssertionError):
            history.propagate_history_nogoods(self.small_base, [self.supported])
        record = deepcopy(self.supported)
        record["status"] = "learned"
        with self.assertRaises(AssertionError):
            history.verify_history_probe(record, self.small_scope)

    def test_duplicate_refutations_are_rejected(self):
        with self.assertRaises(AssertionError):
            history.propagate_history_nogoods(self.base, [self.record, self.record])

    def test_raw_learned_eq_and_neq_are_replayed_not_trusted(self):
        raw = bipyramid_document()
        envelope = solve_triangle_saturation(raw)
        scope = history.make_history_scope(raw, envelope, 0)
        self.assertTrue(scope["prefix"]["learning"]["equalities"]["equal_names"])
        for field in ("equalities", "inequalities"):
            bad = deepcopy(scope)
            bad["prefix"]["learning"][field]["raw_document_sha256"] = "0" * 64
            with self.subTest(field=field), self.assertRaises((AssertionError, ValueError)):
                history.prepare_history_base(resign(bad))

    def test_future_commitment_cannot_enter_earlier_prefix(self):
        bad = deepcopy(self.scope)
        bad["commitments"]["P"] = 2
        with self.assertRaises((AssertionError, ValueError)):
            history.prepare_history_base(resign(bad))
        envelope = deepcopy(self.envelope)
        envelope["run"]["future_events"] = deepcopy(envelope["run"]["events"])
        with self.assertRaises(AssertionError):
            history.make_history_scope(self.raw, envelope, 0)

    def test_rejected_trial_cannot_be_selected_as_persistent(self):
        bad = deepcopy(self.after_reject)
        bad["prefix"]["run"]["final_phase"] = bad["prefix"]["run"]["events"][0]["trial_phase"]
        with self.assertRaises((AssertionError, ValueError)):
            history.prepare_history_base(resign(bad))

    def test_trial_anchor_state_and_eq_leaks_are_rejected(self):
        for mutate in (lambda d: d["anchors"].__setitem__("P", 1),
                       lambda d: d["states"].__setitem__("T", "2000"),
                       lambda d: d.setdefault("equal_names", []).append(["T", "U"])):
            bad = deepcopy(self.after_reject)
            mutate(bad["prefix"]["run"]["phases"][-1]["document"])
            with self.assertRaises(AssertionError):
                history.prepare_history_base(resign(bad))

    def test_rejection_cannot_be_relabelled_as_actual_commitment(self):
        bad = deepcopy(self.after_reject)
        bad["prefix"]["run"]["events"][0]["kind"] = "commit"
        with self.assertRaises(AssertionError):
            history.prepare_history_base(resign(bad))

    def test_bad_raw_graph_and_base_document_are_rejected(self):
        bad = deepcopy(self.scope)
        bad["original_input"]["lines"][0]["id"] = "changed"
        with self.assertRaises(AssertionError):
            history.prepare_history_base(resign(bad))
        base = deepcopy(self.base)
        base["document"].setdefault("states", {})["P"] = "0111"
        with self.assertRaises(AssertionError):
            history.history_candidate_pairs(base)

    def test_trial_tampering_and_counterfeit_conflict_are_rejected(self):
        for mutate in (lambda r: r["trial_document"]["anchors"].__setitem__("U", 3),
                       lambda r: r["trial_outcome"].__setitem__("status", "underdetermined"),
                       lambda r: r["trial_outcome"].__setitem__("status", 1.0)):
            bad = deepcopy(self.record)
            mutate(bad)
            with self.assertRaises(AssertionError):
                history.verify_history_probe(bad, self.scope)

    def test_integer_aliases_and_invalid_prefix_counts_are_rejected(self):
        for value in (True, 1.0, -1, 100):
            with self.subTest(value=value), self.assertRaises(AssertionError):
                history.make_history_scope(self.raw, self.envelope, value)
        for field in ("symbol", "trial_phase", "before_phase"):
            bad = deepcopy(self.envelope)
            bad["run"]["events"][0][field] = True
            with self.subTest(field=field), self.assertRaises(AssertionError):
                history.make_history_scope(self.raw, bad, 0)
        bad = deepcopy(self.scope)
        bad["event_count"] = False
        with self.assertRaises(AssertionError):
            history.prepare_history_base(resign(bad))

    def test_hash_collision_does_not_authorize_different_scope(self):
        alternate = deepcopy(self.scope)
        alternate["source_envelope_sha256"] = "f" * 64
        alternate["scope_sha256"] = self.scope["scope_sha256"]
        with patch.object(history, "_digest", return_value=self.scope["scope_sha256"]), \
                self.assertRaises(AssertionError):
            history.verify_history_probe(self.record, alternate)

    def test_mutating_input_does_not_change_saved_scope_or_base(self):
        raw, envelope = deepcopy(self.small), deepcopy(self.small_envelope)
        scope = history.make_history_scope(raw, envelope, 0)
        base = history.prepare_history_base(scope)
        original = deepcopy(base)
        raw["sides"].append("foreign")
        envelope["run"]["events"].clear()
        scope["commitments"]["A"] = 3
        self.assertEqual(base, original)

    def test_overlay_domains_and_closure_trace_are_bound(self):
        for field in ("overlay", "domains", "status"):
            bad = deepcopy(self.closed)
            if field == "overlay":
                bad[field][0][0] = 0
            elif field == "domains":
                bad[field][0] = []
            else:
                bad[field] = "solved"
            with self.subTest(field=field), self.assertRaises(AssertionError):
                history.audit_history_nogoods(bad, self.scope)

    def test_overlay_audit_does_not_reuse_producer_bit_clear_helper(self):
        with patch.object(history, "_overlay", side_effect=AssertionError("producer helper")):
            self.assertTrue(history.audit_history_nogoods(self.closed, self.scope)["passed"])

    def test_saved_replay_performs_no_oracle_producer_detector_or_closure(self):
        # Patch every loaded alias of forbidden callables, not just original modules.
        names = {"solve_exact", "verify_exact_result", "solve_triangle_saturation",
                 "solve_owned_triangle_saturation", "propagate_owned_contacts",
                 "propagate_saturation_contacts", "propagate_diamond_contacts",
                 "find_triangle_saturations", "find_triangle_saturations_prefilter",
                 "learn_odd_cycle_equalities", "learn_logical_inequalities", "close_matrix"}
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in names:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                side_effect=AssertionError("forbidden " + attribute)))
            scope = history.make_history_scope(self.raw, self.envelope, 1)
            history.prepare_history_base(scope)
            self.assertTrue(history.verify_history_probe(self.record, self.scope)["passed"])
            self.assertTrue(history.audit_history_nogoods(self.closed, self.scope)["passed"])

    def test_real_drawing_geometry_and_adapter_are_fully_bound(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "history-horizontal", "document": drawing}])[0]
        self.assertEqual(exported["status"], "geometry_ok")
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        raw = adapted["contact_document"]
        envelope = solve_triangle_saturation(raw, geometry=geometry)
        scope = history.make_history_scope(raw, envelope, 1, geometry, adapted)
        self.assertEqual(scope["prefix"]["run"]["schedule"], "mother-peer-with-frame-only-fallback-v1")
        self.assertEqual(history.prepare_history_base(scope)["document"]["anchors"], scope["commitments"])
        bad = deepcopy(scope)
        bad["adapted"]["contact_document"]["lines"][0]["id"] = "wrong"
        with self.assertRaises(AssertionError):
            history.prepare_history_base(resign(bad))
        with self.assertRaises(AssertionError):
            history.make_history_scope(raw, envelope, 0, geometry, None)


if __name__ == "__main__":
    unittest.main()
