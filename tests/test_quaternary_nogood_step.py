"""Exercise actual one-step production separately from saved-proof tampering."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import combinations
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_step as core
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_global_restart import export_geometries
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document
from tests.test_quaternary_scoped_nogoods import legal_assignments, make_document


def parent_for(document, event_count=0, geometry=None, adapted=None):
    """Build development evidence; saved production itself never calls this."""
    envelope = solve_triangle_saturation(document, geometry=geometry)
    scope = history.make_history_scope(document, envelope, event_count, geometry, adapted)
    return history.propagate_history_nogoods(history.prepare_history_base(scope), [])


class NogoodSingleStepTests(unittest.TestCase):
    """Small raw graphs test preservation; rejection fixture is abstract only."""

    @classmethod
    def setUpClass(cls):
        """Reuse immutable fixtures and keep exact enumeration out of production."""
        cls.small = make_document(["A", "B", "C"], [("A", "B")])
        cls.parent = parent_for(cls.small)
        cls.committed_parent = parent_for(cls.small, 1)
        cls.rejection_parent = parent_for(raw_saturation_trial_document())
        cls.terminal = parent_for(make_document(["A"], anchors={"A": 1}))

    def test_one_surviving_trial_becomes_one_inconclusive_commit(self):
        with patch.object(core, "propagate_owned_contacts", wraps=core.propagate_owned_contacts) as call:
            result = core.take_low_color_step(self.parent)
        self.assertEqual(call.call_count, 1)
        self.assertEqual((result["kind"], result["literal"], result["extension_claim"]),
                         ("commit", ["A", 1], "inconclusive"))
        self.assertEqual(result["commitments_before"], {})
        self.assertEqual(result["commitments_after"], {"A": 1})
        self.assertEqual(result["after"], result["trial"])
        self.assertEqual(result["trial"]["document"]["states"]["A"], "2000")
        self.assertEqual(result["trial"]["document"]["anchors"], {"A": 1})

    def test_rejected_minimum_ends_the_call_without_trying_next_color(self):
        with patch.object(core, "propagate_owned_contacts", wraps=core.propagate_owned_contacts) as call:
            result = core.take_low_color_step(self.rejection_parent)
        self.assertEqual(call.call_count, 2)  # One trial, one persistent reclosure.
        self.assertEqual((result["kind"], result["literal"], result["extension_claim"]),
                         ("reject", ["P", 1], "refuted"))
        self.assertEqual(result["commitments_before"], result["commitments_after"])
        self.assertEqual(result["trial"]["status"], "conflict")
        self.assertEqual(result["after"]["document"]["anchors"], {"H": 1, "J": 1})
        self.assertEqual(result["after"]["document"]["states"]["P"], "0111")
        for field in ("equal_names", "different_names"):
            self.assertEqual(result["after"]["document"].get(field),
                             self.rejection_parent["base"]["document"].get(field))

    def test_real_prior_commitment_is_retained_and_current_minimum_selected(self):
        result = core.take_low_color_step(self.committed_parent)
        self.assertEqual(result["commitments_before"], {"A": 1})
        self.assertEqual(result["literal"], ["B", 2])
        self.assertEqual(result["commitments_after"], {"A": 1, "B": 2})
        self.assertEqual(result["selection"]["candidate_order"], [2, 3, 4])

    def test_terminal_input_calls_no_structural_producer_or_relation_closure(self):
        with patch.object(core, "propagate_owned_contacts", side_effect=AssertionError("unexpected trial")), \
                patch.object(core, "close_matrix", side_effect=AssertionError("unexpected closure")):
            result = core.take_low_color_step(self.terminal)
        self.assertEqual(result["kind"], "terminal")
        self.assertEqual(result["extension_claim"], "complete-witness")
        self.assertTrue(all(result[field] is None for field in ("selection", "literal", "trial", "after")))
        self.assertEqual(result["commitments_before"], {})
        self.assertEqual(result["commitments_after"], {})

    def test_terminal_budget_in_old_prefix_does_not_prevent_one_new_decision(self):
        # The old prefix cut has probe_limit=0; this separately versioned API
        # explicitly authorizes one new attempt rather than extending old JSON.
        self.assertEqual(self.parent["base"]["scope"]["prefix"]["run"]["probe_limit"], 0)
        self.assertEqual(core.take_low_color_step(self.parent)["kind"], "commit")

    def test_input_is_immutable_and_saved_trial_is_not_aliased_to_after(self):
        before = deepcopy(self.parent)
        result = core.take_low_color_step(self.parent)
        self.assertEqual(self.parent, before)
        result["after"]["document"]["anchors"]["A"] = 4
        self.assertEqual(result["trial"]["document"]["anchors"]["A"], 1)
        result["parent"]["base"]["scope"]["commitments"]["A"] = 3
        self.assertEqual(self.parent, before)

    def test_every_trial_pair_is_a_subset_of_parent_and_structural_relation(self):
        result = core.take_low_color_step(self.parent)
        stage = result["trial"]
        for i, row in enumerate(stage["closure"]["relations"]):
            for j, mask in enumerate(row):
                self.assertEqual(mask & ~self.parent["closure"]["relations"][i][j], 0)
                self.assertEqual(mask & ~stage["structural_outcome"]["relations"][i][j], 0)
                self.assertEqual(stage["intersection"][i][j],
                                 stage["projected_relations"][i][j]
                                 & stage["structural_outcome"]["relations"][i][j])

    def test_all_labeled_simple_graphs_up_to_three_vertices_preserve_raw_solutions(self):
        # Complete enumeration is post-production and tests exactly 11 labeled
        # graphs. It establishes neither plane-map coverage nor completeness.
        graph_count, retained_count = 0, 0
        for n in range(1, 4):
            sides = ["v" + str(i) for i in range(n)]
            possible = list(combinations(sides, 2))
            for mask in range(1 << len(possible)):
                raw = make_document(sides, [edge for k, edge in enumerate(possible) if mask & (1 << k)])
                parent = parent_for(raw)
                result = core.take_low_color_step(parent)
                graph_count += 1
                for assignment in legal_assignments(raw):
                    if result["kind"] == "commit" and assignment[result["literal"][0]] != result["literal"][1]:
                        continue
                    retained_count += 1
                    matrix = (parent["closure"]["relations"] if result["kind"] == "terminal"
                              else result["after"]["closure"]["relations"])
                    self.assertTrue(all(matrix[i][j] & (1 << (4 * (assignment[left] - 1)
                                                                    + assignment[right] - 1))
                                        for i, left in enumerate(sides) for j, right in enumerate(sides)))
        self.assertEqual(graph_count, 11)
        self.assertGreater(retained_count, 0)

    def test_real_geometry_uses_current_mother_schedule(self):
        drawing = {"frame": {"width": 900, "height": 600},
                   "strokes": [{"a": [0, 300], "b": [900, 300]}]}
        exported = export_geometries([{"key": "one-step-horizontal", "document": drawing}])[0]
        self.assertEqual(exported["status"], "geometry_ok")
        geometry = exported["geometry"]
        adapted = adapt_exported_geometry(geometry, drawing=drawing)
        parent = parent_for(adapted["contact_document"], geometry=geometry, adapted=adapted)
        result = core.take_low_color_step(parent)
        self.assertEqual(result["kind"], "commit")
        self.assertEqual(result["selection"]["schedule"], "mother-peer-with-frame-only-fallback-v1")
        self.assertEqual(result["literal"][1], min(parent["domains"][result["selection"]["side"]]))
        self.assertEqual(result["parent"]["base"]["scope"]["prefix"]["run"]["events"], [])

    def test_production_has_no_oracle_or_old_full_solver_calls(self):
        forbidden = {"solve_exact", "verify_exact_result", "solve_triangle_saturation",
                     "solve_owned_triangle_saturation", "solve_low_color"}
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if name.startswith(("scripts.", "fourcolor.")) and module is not None:
                    for attribute in forbidden:
                        if callable(getattr(module, attribute, None)):
                            stack.enter_context(patch.object(module, attribute,
                                                             side_effect=AssertionError("forbidden " + attribute)))
            result = core.take_low_color_step(self.parent)
        self.assertFalse(result["oracle_feedback_to_producer"])
        self.assertFalse(result["old_colors_read"])

    def test_unproved_external_domain_change_is_rejected_before_production(self):
        parent = deepcopy(self.parent)
        parent["domains"][0] = [4]
        with patch.object(core, "propagate_owned_contacts", side_effect=AssertionError("must not reach trial")) as call:
            with self.assertRaises(AssertionError):
                core.take_low_color_step(parent)
        self.assertEqual(call.call_count, 0)


if __name__ == "__main__":
    unittest.main()
