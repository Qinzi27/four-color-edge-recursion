"""Test bounded continuation, strict progress, and raw-solution preservation."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import combinations
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_nogood_chain as core
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.quaternary_nogood_step import take_low_color_step
from scripts.validate_global_restart import export_geometries
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document
from tests.test_quaternary_nogood_step import parent_for
from tests.test_quaternary_scoped_nogoods import legal_assignments, make_document


def seed_for(raw, prefix=0, geometry=None, adapted=None):
    """Build a development seed before testing the new continuation producer."""
    return take_low_color_step(parent_for(raw, prefix, geometry, adapted))


def retained_assignments(raw, commitments):
    """Enumerate original edges independently, then filter actual commitments."""
    return [assignment for assignment in legal_assignments(raw)
            if all(assignment[side] == color for side, color in commitments.items())]


def matrix_contains(matrix, sides, assignment):
    """Inspect every ordered pair, not just unary candidates or display labels."""
    return all(matrix[i][j] & (1 << (4 * (assignment[left] - 1) + assignment[right] - 1))
               for i, left in enumerate(sides) for j, right in enumerate(sides))


class NogoodChainTests(unittest.TestCase):
    """Large rejection controls are abstract and never claimed exhaustive."""

    @classmethod
    def setUpClass(cls):
        """Reuse seeds so individual tests measure new continuation behavior."""
        cls.raw = make_document(["A", "B", "C", "D"])
        cls.seed = seed_for(cls.raw)
        cls.rejected_seed = seed_for(raw_saturation_trial_document())
        extra = raw_saturation_trial_document()
        extra["sides"].insert(0, "X")
        cls.internal_rejection_seed = seed_for(extra)
        cls.terminal_seed = seed_for(make_document(["A"], anchors={"A": 1}))
        cls.solved_commit_seed = seed_for(make_document(["A"]))

    def test_zero_budget_returns_exact_retained_seed_state(self):
        with patch.object(core, "propagate_owned_contacts", side_effect=AssertionError("unexpected trial")), \
                patch.object(core, "close_matrix", side_effect=AssertionError("unexpected closure")):
            result = core.continue_low_color_chain(self.seed, step_limit=0)
        self.assertEqual(result["events"], [])
        self.assertEqual(result["initial_state"], result["final_state"])
        self.assertEqual(result["initial_state"]["commitments"], {"A": 1})
        self.assertEqual(result["initial_state"]["relations"], self.seed["after"]["closure"]["relations"])
        self.assertEqual(result["stop_reason"], "step-limit-exhausted")

    def test_one_and_multiple_events_continue_without_restarting_seed(self):
        one = core.continue_low_color_chain(self.seed, step_limit=1)
        several = core.continue_low_color_chain(self.seed, step_limit=2)
        self.assertEqual([event["literal"] for event in one["events"]], [["B", 1]])
        self.assertEqual([event["literal"] for event in several["events"]], [["B", 1], ["C", 1]])
        self.assertEqual(several["events"][0], one["events"][0])
        self.assertEqual(several["final_state"]["commitments"], {"A": 1, "B": 1, "C": 1})
        self.assertEqual(several["stop_reason"], "step-limit-exhausted")
        self.assertEqual(several["final_state"]["status"], "underdetermined")

    def test_sufficient_budget_stops_at_solved_without_extra_calls(self):
        with patch.object(core, "propagate_owned_contacts", wraps=core.propagate_owned_contacts) as call:
            result = core.continue_low_color_chain(self.seed, step_limit=44)
        self.assertEqual(len(result["events"]), 3)
        self.assertEqual(call.call_count, 3)
        self.assertEqual(result["stop_reason"], "solved")
        self.assertEqual(result["final_state"]["commitments"], {"A": 1, "B": 1, "C": 1, "D": 1})
        self.assertEqual([e["extension_claim"] for e in result["events"]],
                         ["inconclusive", "inconclusive", "complete-witness"])

    def test_seed_rejection_is_retained_before_next_low_color_attempt(self):
        self.assertEqual((self.rejected_seed["kind"], self.rejected_seed["literal"]), ("reject", ["P", 1]))
        result = core.continue_low_color_chain(self.rejected_seed, step_limit=1)
        self.assertEqual(result["events"][0]["literal"], ["P", 2])
        self.assertEqual(result["events"][0]["kind"], "commit")
        self.assertNotIn("P", result["initial_state"]["commitments"])
        self.assertEqual(result["initial_state"]["document"]["states"]["P"], "0111")
        self.assertEqual(result["final_state"]["commitments"], {"P": 2})

    def test_rejection_inside_chain_is_followed_by_next_current_candidate(self):
        self.assertEqual(self.internal_rejection_seed["literal"], ["X", 1])
        with patch.object(core, "propagate_owned_contacts", wraps=core.propagate_owned_contacts) as call:
            result = core.continue_low_color_chain(self.internal_rejection_seed, step_limit=2)
        self.assertEqual([(e["kind"], e["literal"]) for e in result["events"]],
                         [("reject", ["P", 1]), ("commit", ["P", 2])])
        self.assertEqual(call.call_count, 3)  # Failed trial, persistent state, next trial.
        self.assertEqual(result["events"][0]["commitments_after"], {"X": 1})
        self.assertNotIn("P", result["events"][0]["after"]["document"]["anchors"])
        self.assertEqual(result["events"][1]["commitments_before"], {"X": 1})
        self.assertEqual(result["final_state"]["commitments"], {"X": 1, "P": 2})

    def test_terminal_status_takes_precedence_over_zero_budget(self):
        for seed in (self.terminal_seed, self.solved_commit_seed):
            with self.subTest(kind=seed["kind"]), \
                    patch.object(core, "propagate_owned_contacts", side_effect=AssertionError("terminal trial")), \
                    patch.object(core, "close_matrix", side_effect=AssertionError("terminal closure")):
                result = core.continue_low_color_chain(seed, step_limit=0)
            self.assertEqual(result["events"], [])
            self.assertEqual(result["stop_reason"], "solved")
            self.assertEqual(result["initial_state"], result["final_state"])
            self.assertEqual(result["initial_state"]["commitments"], seed["commitments_after"])

    def test_domain_mass_strictly_decreases_and_no_pair_constraint_expands(self):
        result = core.continue_low_color_chain(self.internal_rejection_seed, step_limit=44)
        state = result["initial_state"]
        for index, event in enumerate(result["events"]):
            self.assertEqual(event["index"], index)
            self.assertEqual(event["mass_before"], sum(map(len, state["domains"])))
            self.assertEqual(event["mass_after"], sum(map(len, event["after"]["domains"])))
            self.assertLess(event["mass_after"], event["mass_before"])
            next_matrix = event["after"]["closure"]["relations"]
            self.assertTrue(all(new & ~old == 0 for row, next_row in zip(state["relations"], next_matrix)
                                for old, new in zip(row, next_row)))
            state = {"domains": event["after"]["domains"], "relations": next_matrix}
        self.assertLessEqual(len(result["events"]), sum(map(len, result["initial_state"]["domains"])))

    def test_all_small_raw_solutions_survive_every_matching_actual_prefix(self):
        # Exhaust exactly 11 labeled simple graphs on 1..3 vertices. All calls
        # to the producer finish before raw assignments are inspected per case.
        graph_count, checked_assignments = 0, 0
        for n in range(1, 4):
            sides = ["v" + str(i) for i in range(n)]
            possible = list(combinations(sides, 2))
            for mask in range(1 << len(possible)):
                raw = make_document(sides, [edge for i, edge in enumerate(possible) if mask & (1 << i)])
                result = core.continue_low_color_chain(seed_for(raw), step_limit=4 * n)
                graph_count += 1
                self.assertEqual(result["stop_reason"], "solved")
                for event in result["events"]:
                    side, color = event["literal"]
                    trial_fixed = {**event["commitments_before"], side: color}
                    for phase, fixed in (("trial", trial_fixed), ("after", event["commitments_after"])):
                        assignments = retained_assignments(raw, fixed)
                        self.assertGreater(len(assignments), 0)
                        for assignment in assignments:
                            checked_assignments += 1
                            self.assertTrue(matrix_contains(event[phase]["closure"]["relations"], sides, assignment))
        self.assertEqual(graph_count, 11)
        self.assertGreater(checked_assignments, 0)

    def test_real_geometry_chain_reuses_topology_but_reads_current_domains(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "chain-horizontal", "document": drawing}])[0]
        self.assertEqual(exported["status"], "geometry_ok")
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        seed = seed_for(adapted["contact_document"], geometry=geometry, adapted=adapted)
        result = core.continue_low_color_chain(seed, step_limit=44)
        self.assertEqual(result["stop_reason"], "solved")
        self.assertTrue(result["events"])
        domains = result["initial_state"]["domains"]
        for event in result["events"]:
            self.assertEqual(event["selection"]["schedule"], "mother-peer-with-frame-only-fallback-v1")
            self.assertEqual(event["literal"][1], min(domains[event["selection"]["side"]]))
            domains = event["after"]["domains"]

    def test_flat_ledger_and_snapshots_do_not_alias_seed_or_each_other(self):
        original = deepcopy(self.seed)
        result = core.continue_low_color_chain(self.seed, step_limit=2)
        self.assertEqual(self.seed, original)
        self.assertTrue(all("seed_step" not in event and "parent" not in event for event in result["events"]))
        result["events"][0]["after"]["document"]["anchors"]["B"] = 4
        self.assertEqual(result["events"][0]["trial"]["document"]["anchors"]["B"], 1)
        self.assertEqual(result["events"][1]["trial"]["document"]["anchors"]["B"], 1)
        result["final_state"]["document"]["anchors"]["C"] = 4
        self.assertEqual(result["events"][1]["after"]["document"]["anchors"]["C"], 1)
        result["seed_step"]["commitments_after"]["A"] = 4
        self.assertEqual(self.seed, original)

    def test_invalid_budget_rejected_before_any_audit_or_production(self):
        for value in (True, False, -1, 1.0, None, "2"):
            with self.subTest(value=value), \
                    patch.object(core, "audit_low_color_step", side_effect=AssertionError("unexpected audit")) as audit:
                with self.assertRaises(AssertionError):
                    core.continue_low_color_chain(self.seed, step_limit=value)
                self.assertEqual(audit.call_count, 0)

    def test_unproved_seed_state_is_rejected_before_new_production(self):
        seed = deepcopy(self.seed)
        seed["commitments_after"]["A"] = 4
        with patch.object(core, "propagate_owned_contacts", side_effect=AssertionError("unexpected trial")) as call:
            with self.assertRaises(AssertionError):
                core.continue_low_color_chain(seed, step_limit=44)
        self.assertEqual(call.call_count, 0)

    def test_continuation_never_calls_oracle_or_restarts_old_producer(self):
        forbidden = {"solve_exact", "verify_exact_result", "take_low_color_step",
                     "solve_triangle_saturation", "solve_owned_triangle_saturation", "solve_low_color"}
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                             side_effect=AssertionError("forbidden " + attribute)))
            result = core.continue_low_color_chain(self.seed, step_limit=44)
        self.assertEqual(result["stop_reason"], "solved")
        self.assertFalse(result["oracle_feedback_to_producer"])
        self.assertFalse(result["old_colors_read"])


if __name__ == "__main__":
    unittest.main()
