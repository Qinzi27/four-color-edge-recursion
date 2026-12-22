"""Attack single-event evidence and preserve pair-only bans across a real commit."""

from contextlib import ExitStack
from copy import deepcopy
import sys
import unittest
from unittest.mock import patch

from scripts import check_quaternary_nogood_step as checker
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_step as producer
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document


def closed_prefix(raw, count=0):
    """Build a checked abstract control without claiming geometric realizability."""
    saved = solve_triangle_saturation(raw)
    scope = history.make_history_scope(raw, saved, count)
    base = history.prepare_history_base(scope)
    return history.propagate_history_nogoods(base, [])


class SingleStepCheckTests(unittest.TestCase):
    """Setup produces evidence; each audit test replays or tampers with snapshots."""

    @classmethod
    def setUpClass(cls):
        """Keep the costly joined-K4 controls separate from bounded enumeration."""
        cls.raw = raw_saturation_trial_document()
        cls.reject_parent = closed_prefix(cls.raw)
        cls.rejection = producer.take_low_color_step(cls.reject_parent)
        # X is chosen first but is physically unrelated to the P,T refutation.
        # The commit X=1 must retain a P=1,T=1 ban that domains cannot express.
        extra = deepcopy(cls.raw)
        extra["sides"].insert(0, "X")
        base = closed_prefix(extra)["base"]
        proof = history.probe_history_pair(base, [["P", 1], ["T", 1]])
        if proof["status"] != "learned":
            raise AssertionError("pair-only control lost its structural refutation")
        cls.parent = history.propagate_history_nogoods(base, [proof])
        cls.commit = producer.take_low_color_step(cls.parent)
        cls.prior_commit_parent = closed_prefix(cls.raw, 2)
        cls.prior_commit = producer.take_low_color_step(cls.prior_commit_parent)
        terminal_raw = {"sides": ["A"], "lines": [], "anchors": {"A": 1}}
        cls.terminal_parent = closed_prefix(terminal_raw)
        cls.terminal = producer.take_low_color_step(cls.terminal_parent)

    def check(self, record, expected_scope=None):
        """Bind a record to full external source content, not merely its digest."""
        return checker.audit_low_color_step(record, record["parent"]["base"]["scope"]
                                            if expected_scope is None else expected_scope)

    def test_commit_retains_binary_ban_with_both_single_candidates_still_present(self):
        checked = self.check(self.commit)
        self.assertEqual((checked["kind"], checked["literal"]), ("commit", ["X", 1]))
        self.assertEqual(self.commit["extension_claim"], "inconclusive")
        sides = self.parent["base"]["document"]["sides"]
        p, t = sides.index("P"), sides.index("T")
        after = self.commit["after"]
        self.assertIn(1, after["domains"][p])
        self.assertIn(1, after["domains"][t])
        # Structural projection alone allows the pair; retained parent proof
        # removes it in both directed entries all the way to the final matrix.
        self.assertTrue(after["structural_outcome"]["relations"][p][t] & 1)
        for field in ("projected_relations", "intersection"):
            self.assertFalse(after[field][p][t] & 1)
            self.assertFalse(after[field][t][p] & 1)
        self.assertFalse(after["closure"]["relations"][p][t] & 1)
        self.assertEqual(self.commit["commitments_after"], {"X": 1})

    def test_domain_only_reconstruction_and_lost_pair_intersection_are_rejected(self):
        sides = self.parent["base"]["document"]["sides"]
        p, t = sides.index("P"), sides.index("T")
        for field in ("projected_relations", "intersection"):
            bad = deepcopy(self.commit)
            bad["trial"][field][p][t] |= 1
            bad["trial"][field][t][p] |= 1
            bad["after"] = deepcopy(bad["trial"])
            with self.subTest(field=field), self.assertRaises(AssertionError):
                self.check(bad)

    def test_rejection_discharges_anchor_and_all_trial_only_projection(self):
        checked = self.check(self.rejection)
        self.assertEqual((checked["kind"], checked["literal"]), ("reject", ["P", 1]))
        self.assertEqual(self.rejection["trial"]["document"]["anchors"]["P"], 1)
        after = self.rejection["after"]["document"]
        self.assertEqual(after["anchors"], {"H": 1, "J": 1})
        self.assertEqual(after["states"]["P"], "0111")
        self.assertEqual(checked["commitments_before"], checked["commitments_after"])
        for field in ("anchors", "states", "equal_names"):
            bad = deepcopy(self.rejection)
            if field == "anchors":
                bad["after"]["document"][field]["P"] = 1
            elif field == "states":
                bad["after"]["document"][field]["P"] = "2000"
            else:
                bad["after"]["document"].setdefault(field, []).append(["P", "T"])
            with self.subTest(field=field), self.assertRaises(AssertionError):
                self.check(bad)

    def test_actual_prior_commitments_cannot_be_withdrawn_changed_or_fabricated(self):
        self.assertEqual(self.prior_commit["commitments_before"], {"P": 2})
        self.check(self.prior_commit)
        for field, value in (("commitments_before", {}), ("commitments_before", {"P": 3}),
                             ("commitments_after", {}), ("commitments_after", {"P": 3}),
                             ("commitments_after", {"P": 2, "H": 1})):
            bad = deepcopy(self.prior_commit)
            bad[field] = value
            with self.subTest(field=field, value=value), self.assertRaises(AssertionError):
                self.check(bad)

    def test_rejection_cannot_smuggle_trial_into_actual_commitments(self):
        bad = deepcopy(self.rejection)
        bad["commitments_after"]["P"] = 1
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_selection_and_minimum_color_are_bound_to_current_parent(self):
        for mutation in ("side", "color", "order", "selection", "boolean"):
            bad = deepcopy(self.commit)
            if mutation == "side":
                bad["literal"][0] = "P"
            elif mutation == "color":
                bad["literal"][1] = 2
            elif mutation == "order":
                bad["selection"]["candidate_order"].reverse()
            elif mutation == "selection":
                bad["selection"]["side"] = 1
            else:
                bad["literal"][1] = True
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_commit_requires_exact_saved_trial_including_pair_matrix(self):
        bad = deepcopy(self.commit)
        bad["after"]["domains"][0] = [2]
        with self.assertRaises(AssertionError):
            self.check(bad)
        bad = deepcopy(self.commit)
        bad["after"]["document"]["anchors"].pop("X")
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_forged_status_event_and_overstated_claim_are_rejected(self):
        for field, value in (("kind", "reject"), ("kind", "terminal"),
                             ("extension_claim", "complete-witness"),
                             ("extension_claim", "extendible")):
            bad = deepcopy(self.commit)
            bad[field] = value
            with self.subTest(field=field, value=value), self.assertRaises(AssertionError):
                self.check(bad)
        bad = deepcopy(self.rejection)
        bad["trial"]["status"] = "underdetermined"
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_terminal_has_no_fabricated_trial_or_new_commitment(self):
        checked = self.check(self.terminal)
        self.assertEqual((checked["kind"], checked["status"]), ("terminal", "solved"))
        for field in ("selection", "literal", "trial", "after"):
            bad = deepcopy(self.terminal)
            bad[field] = deepcopy(self.commit[field])
            with self.subTest(field=field), self.assertRaises(AssertionError):
                self.check(bad)
        bad = deepcopy(self.terminal)
        bad["commitments_after"] = {"A": 1}
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_external_scope_and_parent_proof_cannot_be_substituted(self):
        different = deepcopy(self.parent["base"]["scope"])
        different["source_envelope_sha256"] = "f" * 64
        with self.assertRaises(AssertionError):
            self.check(self.commit, different)
        bad = deepcopy(self.commit)
        bad["parent"]["records"] = []
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_strict_fields_floats_booleans_flags_and_cycles_are_rejected(self):
        for mutation in ("extra", "missing", "version", "float", "bool", "oracle", "archive", "cycle"):
            bad = deepcopy(self.commit)
            if mutation == "extra":
                bad["unproved"] = True
            elif mutation == "missing":
                del bad["trial"]["intersection"]
            elif mutation == "version":
                bad["version"] = "different"
            elif mutation == "float":
                bad["literal"][1] = 1.0
            elif mutation == "bool":
                bad["trial"]["closure"]["revisions"] = True
            elif mutation == "oracle":
                bad["oracle_feedback_to_producer"] = True
            elif mutation == "archive":
                bad["old_colors_read"] = True
            else:
                bad["trial"]["extra"] = bad
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_replay_calls_no_producer_projection_intersection_or_exact_oracle(self):
        forbidden = {"take_low_color_step", "solve_exact", "verify_exact_result", "relation_closure",
                     "compose", "transpose", "close_matrix", "solve_triangle_saturation",
                     "propagate_owned_contacts", "propagate_saturation_contacts",
                     "propagate_diamond_contacts", "propagate_wheel_contacts", "propagate_contacts",
                     "find_triangle_saturations", "find_triangle_saturations_prefilter",
                     "find_conditional_diamonds", "learn_odd_cycle_equalities",
                     "learn_logical_inequalities", "probe_history_pair", "prepare_history_base",
                     "propagate_history_nogoods"}
        with ExitStack() as stack:
            # Forbid every imported alias, not just the function's home module.
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                side_effect=AssertionError("forbidden " + attribute)))
            # The producer's private implementation is also unavailable even
            # if a checker accidentally imports a seemingly harmless helper.
            for attribute, value in list(vars(producer).items()):
                if attribute.startswith("_") and not attribute.startswith("__") and callable(value):
                    stack.enter_context(patch.object(producer, attribute,
                                        side_effect=AssertionError("producer helper " + attribute)))
            for record in (self.commit, self.rejection, self.terminal):
                checked = self.check(record)
                self.assertTrue(checked["passed"])
                self.assertEqual((checked["producer_calls"], checked["oracle_calls"]), (0, 0))

    def test_audit_does_not_mutate_parent_or_one_step_evidence(self):
        before = deepcopy(self.commit)
        self.check(self.commit)
        self.assertEqual(self.commit, before)


if __name__ == "__main__":
    unittest.main()
