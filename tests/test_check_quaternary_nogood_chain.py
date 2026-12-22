"""Attack continuous proof ledgers and retain binary bans through multiple events."""

from contextlib import ExitStack
from copy import deepcopy
import sys
import unittest
from unittest.mock import patch

from scripts import check_quaternary_nogood_chain as checker
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_chain as producer
from scripts.quaternary_nogood_step import take_low_color_step
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document


def seed_for(raw, pair=None):
    """Generate only abstract development evidence; no geometry claim or oracle."""
    archived = solve_triangle_saturation(raw)
    scope = history.make_history_scope(raw, archived, 0)
    base = history.prepare_history_base(scope)
    records = [] if pair is None else [history.probe_history_pair(base, pair)]
    return take_low_color_step(history.propagate_history_nogoods(base, records))


def state_after(event):
    """Rebuild test adversary snapshots explicitly without producer state helpers."""
    stage = event["after"]
    return {"document": deepcopy(stage["document"]),
            "relations": deepcopy(stage["closure"]["relations"]),
            "domains": deepcopy(stage["domains"]), "status": stage["status"],
            "commitments": deepcopy(event["commitments_after"])}


class NogoodChainCheckTests(unittest.TestCase):
    """Produce fixtures once; every test checks stored evidence independently."""

    @classmethod
    def setUpClass(cls):
        """Large fixtures exercise proof retention only, not exhaustive assignments."""
        small = {"sides": ["A", "B", "C", "D"], "lines": []}
        cls.seed = seed_for(small)
        cls.complete = producer.continue_low_color_chain(cls.seed, step_limit=12)
        cls.limited = producer.continue_low_color_chain(cls.seed, step_limit=2)
        cls.zero = producer.continue_low_color_chain(cls.seed, step_limit=0)
        rejection_raw = raw_saturation_trial_document()
        rejection_raw["sides"].insert(0, "X")
        cls.rejection_seed = seed_for(rejection_raw)
        cls.rejection = producer.continue_low_color_chain(cls.rejection_seed, step_limit=2)
        joint_raw = raw_saturation_trial_document()
        joint_raw["sides"] = ["X", "Y", "Z"] + joint_raw["sides"]
        cls.joint_seed = seed_for(joint_raw, [["P", 1], ["T", 1]])
        cls.joint = producer.continue_low_color_chain(cls.joint_seed, step_limit=2)
        terminal = seed_for({"sides": ["A"], "lines": [], "anchors": {"A": 1}})
        cls.terminal = producer.continue_low_color_chain(terminal, step_limit=12)

    def check(self, record, expected_scope=None):
        """Bind a chain to complete external original-prefix evidence."""
        scope = (record["seed_step"]["parent"]["base"]["scope"]
                 if expected_scope is None else expected_scope)
        return checker.audit_low_color_chain(record, scope)

    def test_flat_ledger_replays_three_new_commits_to_terminal_state(self):
        checked = self.check(self.complete)
        self.assertEqual([event["literal"] for event in self.complete["events"]],
                         [["B", 1], ["C", 1], ["D", 1]])
        self.assertEqual((checked["status"], checked["stop_reason"]), ("solved", "solved"))
        self.assertEqual((checked["new_events"], checked["new_commits"], checked["new_rejections"]),
                         (3, 3, 0))
        self.assertEqual(checked["commitments"], {"A": 1, "B": 1, "C": 1, "D": 1})
        self.assertEqual((checked["initial_mass"], checked["final_mass"]), (13, 4))
        self.assertTrue(all("seed_step" not in event for event in self.complete["events"]))

    def test_two_new_commits_preserve_pair_only_ban_and_both_unary_candidates(self):
        checked = self.check(self.joint)
        self.assertEqual([event["literal"] for event in self.joint["events"]], [["Y", 1], ["Z", 1]])
        self.assertEqual(checked["status"], "underdetermined")
        sides = self.joint["initial_state"]["document"]["sides"]
        p, t = sides.index("P"), sides.index("T")
        for event in self.joint["events"]:
            stage = event["after"]
            self.assertIn(1, stage["domains"][p])
            self.assertIn(1, stage["domains"][t])
            self.assertTrue(stage["structural_outcome"]["relations"][p][t] & 1)
            self.assertFalse(stage["projected_relations"][p][t] & 1)
            self.assertFalse(stage["intersection"][p][t] & 1)
            self.assertFalse(stage["closure"]["relations"][p][t] & 1)
        self.assertEqual(checked["commitments"], {"X": 1, "Y": 1, "Z": 1})

    def test_pair_information_cannot_disappear_in_a_later_event(self):
        sides = self.joint["initial_state"]["document"]["sides"]
        p, t = sides.index("P"), sides.index("T")
        for field in ("projected_relations", "intersection"):
            bad = deepcopy(self.joint)
            stage = bad["events"][1]["trial"]
            stage[field][p][t] |= 1
            stage[field][t][p] |= 1
            bad["events"][1]["after"] = deepcopy(stage)
            with self.subTest(field=field), self.assertRaises(AssertionError):
                self.check(bad)

    def test_rejection_then_commit_keeps_exclusion_and_discharge(self):
        checked = self.check(self.rejection)
        first, second = self.rejection["events"]
        self.assertEqual([(row["kind"], row["literal"]) for row in (first, second)],
                         [("reject", ["P", 1]), ("commit", ["P", 2])])
        self.assertEqual(first["commitments_before"], first["commitments_after"])
        self.assertEqual(first["after"]["document"]["states"]["P"], "0111")
        self.assertNotIn("P", first["after"]["document"]["anchors"])
        self.assertEqual(second["selection"]["candidate_order"], [2, 3, 4])
        self.assertEqual(checked["commitments"], {"X": 1, "P": 2})
        self.assertEqual((checked["new_commits"], checked["new_rejections"]), (1, 1))

    def test_rejection_cannot_leak_trial_anchor_or_discard_persistent_complement(self):
        for mutation in ("anchor", "domain", "retry", "commitment", "trial_equalities"):
            bad = deepcopy(self.rejection)
            first, second = bad["events"]
            if mutation == "anchor":
                first["after"]["document"]["anchors"]["P"] = 1
            elif mutation == "domain":
                first["after"]["document"]["states"]["P"] = "1111"
            elif mutation == "retry":
                second["literal"] = ["P", 1]
            elif mutation == "commitment":
                first["commitments_after"]["P"] = 1
            else:
                first["after"]["document"].setdefault("equal_names", []).append(["P", "T"])
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_later_events_cannot_restart_from_seed_or_withdraw_earlier_commit(self):
        for mutation in ("restart", "premises", "anchors", "relation"):
            bad = deepcopy(self.complete)
            later = bad["events"][1]
            if mutation == "restart":
                bad["events"][1] = deepcopy(bad["events"][0])
                bad["events"][1]["index"] = 1
            elif mutation == "premises":
                later["commitments_before"] = deepcopy(bad["initial_state"]["commitments"])
            elif mutation == "anchors":
                later["trial"]["document"]["anchors"].pop("B")
            else:
                later["trial"]["projected_relations"] = deepcopy(bad["initial_state"]["relations"])
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_missing_reordered_or_extra_events_cannot_form_a_valid_chain(self):
        for mutation in ("middle", "last", "reorder", "extra", "index"):
            bad = deepcopy(self.complete)
            if mutation == "middle":
                bad["events"].pop(1)
                bad["events"][1]["index"] = 1
            elif mutation == "last":
                bad["events"].pop()
                bad["final_state"] = state_after(bad["events"][-1])
                bad["stop_reason"] = "step-limit-exhausted"
            elif mutation == "reorder":
                bad["events"][0], bad["events"][1] = bad["events"][1], bad["events"][0]
                for i, event in enumerate(bad["events"]):
                    event["index"] = i
            elif mutation == "extra":
                bad["events"].append(deepcopy(bad["events"][-1]))
                bad["events"][-1]["index"] = 3
            else:
                bad["events"][1]["index"] = 0
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_initial_and_final_states_must_match_complete_reconstructed_evidence(self):
        for field in ("document", "relations", "domains", "status", "commitments"):
            for state_name in ("initial_state", "final_state"):
                bad = deepcopy(self.complete)
                state = bad[state_name]
                if field == "document":
                    state[field]["lines"] = [{"id": "new", "left": "A", "right": "B", "kind": "separator"}]
                elif field == "relations":
                    state[field][0][0] = 0
                elif field == "domains":
                    state[field][0] = [4]
                elif field == "status":
                    state[field] = "unknown"
                else:
                    state[field] = {}
                with self.subTest(field=field, state=state_name), self.assertRaises(AssertionError):
                    self.check(bad)

    def test_mass_is_exact_strictly_decreasing_and_not_boolean(self):
        for field in ("mass_before", "mass_after"):
            for value in (True, 1.0, -1, 999):
                bad = deepcopy(self.complete)
                bad["events"][1][field] = value
                with self.subTest(field=field, value=value), self.assertRaises(AssertionError):
                    self.check(bad)
        bad = deepcopy(self.complete)
        bad["events"][1]["mass_after"] = bad["events"][1]["mass_before"]
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_zero_limit_is_valid_only_with_unchanged_underdetermined_state(self):
        checked = self.check(self.zero)
        self.assertEqual((checked["new_events"], checked["stop_reason"]), (0, "step-limit-exhausted"))
        self.assertEqual(self.zero["initial_state"], self.zero["final_state"])
        bad = deepcopy(self.zero)
        bad["stop_reason"] = "solved"
        with self.assertRaises(AssertionError):
            self.check(bad)
        bad = deepcopy(self.complete)
        bad["step_limit"] = 0
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_stop_reason_and_step_limit_cannot_hide_an_incomplete_chain(self):
        self.assertEqual(self.check(self.limited)["stop_reason"], "step-limit-exhausted")
        for value in (True, 2.0, -1, 3):
            bad = deepcopy(self.limited)
            bad["step_limit"] = value
            with self.subTest(value=value), self.assertRaises(AssertionError):
                self.check(bad)
        for reason in ("conflict", "solved", "unknown"):
            bad = deepcopy(self.limited)
            bad["stop_reason"] = reason
            with self.subTest(reason=reason), self.assertRaises(AssertionError):
                self.check(bad)

    def test_terminal_seed_needs_no_new_events(self):
        checked = self.check(self.terminal)
        self.assertEqual((checked["new_events"], checked["status"]), (0, "solved"))
        bad = deepcopy(self.terminal)
        bad["events"] = [deepcopy(self.complete["events"][0])]
        with self.assertRaises(AssertionError):
            self.check(bad)

    def test_full_seed_scope_is_checked_and_cannot_be_replaced_by_hash(self):
        different = deepcopy(self.seed["parent"]["base"]["scope"])
        different["source_envelope_sha256"] = "a" * 64
        with self.assertRaises(AssertionError):
            self.check(self.complete, different)
        bad = deepcopy(self.complete)
        bad["seed_step"]["commitments_after"]["A"] = 3
        with self.assertRaises(AssertionError):
            self.check(bad)
        bad = deepcopy(self.complete)
        bad["seed_step"] = {"scope_sha256": self.seed["parent"]["base"]["scope"]["scope_sha256"]}
        with self.assertRaises(AssertionError):
            self.check(bad, self.seed["parent"]["base"]["scope"])

    def test_strict_schema_literal_types_and_claims(self):
        for mutation in ("extra", "event_extra", "missing", "version", "literal", "index",
                         "oracle", "archive", "claim", "cycle"):
            bad = deepcopy(self.complete)
            if mutation == "extra":
                bad["unproved"] = 1
            elif mutation == "event_extra":
                bad["events"][1]["seed_step"] = deepcopy(self.seed)
            elif mutation == "missing":
                del bad["events"][1]["trial"]["intersection"]
            elif mutation == "version":
                bad["version"] = "other"
            elif mutation == "literal":
                bad["events"][1]["literal"][1] = True
            elif mutation == "index":
                bad["events"][1]["index"] = True
            elif mutation == "oracle":
                bad["oracle_feedback_to_producer"] = True
            elif mutation == "archive":
                bad["old_colors_read"] = True
            elif mutation == "claim":
                bad["events"][0]["extension_claim"] = "complete-witness"
            else:
                bad["events"][0]["trial"]["cycle"] = bad
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                self.check(bad)

    def test_replay_calls_no_producer_private_helpers_or_exact_oracle(self):
        forbidden = {"continue_low_color_chain", "take_low_color_step", "solve_exact", "verify_exact_result",
                     "relation_closure", "compose", "transpose", "close_matrix", "solve_triangle_saturation",
                     "propagate_owned_contacts", "propagate_saturation_contacts", "propagate_diamond_contacts",
                     "propagate_wheel_contacts", "propagate_contacts", "find_triangle_saturations",
                     "find_triangle_saturations_prefilter", "find_conditional_diamonds",
                     "learn_odd_cycle_equalities", "learn_logical_inequalities", "probe_history_pair",
                     "prepare_history_base", "propagate_history_nogoods"}
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                side_effect=AssertionError("forbidden " + attribute)))
            for attribute, value in list(vars(producer).items()):
                if attribute.startswith("_") and not attribute.startswith("__") and callable(value):
                    stack.enter_context(patch.object(producer, attribute,
                                        side_effect=AssertionError("producer helper " + attribute)))
            for record in (self.complete, self.rejection, self.joint, self.terminal):
                checked = self.check(record)
                self.assertTrue(checked["passed"])
                self.assertEqual((checked["producer_calls"], checked["oracle_calls"]), (0, 0))

    def test_replay_preserves_saved_input_and_nested_proofs(self):
        before = deepcopy(self.joint)
        self.check(self.joint)
        self.assertEqual(self.joint, before)


if __name__ == "__main__":
    unittest.main()
