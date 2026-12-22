"""Check scope-isolated nogood propagation and independent matrix replay."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import product
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_nogood_closure as closure
from scripts import quaternary_scoped_nogoods as scoped


def pentagonal_bipyramid():
    """Two apex identities share a five-cycle, with no apex-to-apex edge."""
    sides = ["v" + str(i) for i in range(7)]
    edges = [(apex, 2 + i) for apex in (0, 1) for i in range(5)]
    edges += [(2 + i, 2 + (i + 1) % 5) for i in range(5)]
    return {"sides": sides, "lines": [
        {"id": "e" + str(i), "left": sides[a], "right": sides[b], "kind": "separator"}
        for i, (a, b) in enumerate(edges)]}


class MatrixClosureTests(unittest.TestCase):
    """Low-level inputs establish only matrix semantics, not graph provenance."""

    def setUp(self):
        """A pair supported only by name 1 requires both diagonal projections."""
        self.initial = [[0x21, 1], [1, 0x21]]
        self.result = closure.close_matrix(self.initial)

    def test_repeated_indices_project_domains_and_replay_is_independent(self):
        before = deepcopy(self.initial)
        with patch.object(closure, "relation_closure", side_effect=AssertionError("producer forbidden")):
            checked = closure.audit_matrix_closure(self.initial, self.result)
        self.assertEqual(checked["domains"], [[1], [1]])
        self.assertEqual(checked["status"], "solved")
        self.assertEqual(self.initial, before)
        self.assertTrue(any(len({step["i"], step["j"], step["via"]}) < 3
                            for step in self.result["trace"]))

    def test_empty_initial_relation_is_conflict_with_no_required_fixed_point(self):
        result = closure.close_matrix([[0]])
        checked = closure.audit_matrix_closure([[0]], result)
        self.assertEqual(checked["status"], "conflict")
        self.assertEqual(checked["final_fixed_point"], "not_required_after_conflict")

    def test_nonempty_underdetermined_matrix_is_not_a_completion_claim(self):
        initial = [[0x8421, 65535], [65535, 0x8421]]
        checked = closure.audit_matrix_closure(initial, closure.close_matrix(initial))
        self.assertEqual(checked["status"], "underdetermined")
        self.assertNotIn("extendible", checked)

    def test_reject_missing_repeated_index_fixed_point_even_with_empty_trace(self):
        forged = {"relations": deepcopy(self.initial), "trace": [], "conflict": False, "revisions": 0}
        with self.assertRaisesRegex(AssertionError, "full fixed point"):
            closure.audit_matrix_closure(self.initial, forged)

    def test_reject_boolean_negative_oversized_nonsquare_and_nondiagonal_masks(self):
        for matrix in ([], [[True]], [[-1]], [[65536]], [[2]], [[1, 0]], [[1, 2], [2, 1]]):
            with self.subTest(matrix=matrix), self.assertRaises(AssertionError):
                closure.close_matrix(matrix)
            with self.subTest(audit_matrix=matrix), self.assertRaises(AssertionError):
                closure.audit_matrix_closure(matrix, self.result)

    def test_reject_tampered_trace_fields_premises_deletions_and_final_matrix(self):
        for field, value in (("i", True), ("j", 99), ("via", -1), ("before", 65535),
                             ("left", 0), ("right", 0), ("after", 0), ("removed", 0)):
            changed = deepcopy(self.result)
            changed["trace"][0][field] = value
            with self.subTest(field=field), self.assertRaises(AssertionError):
                closure.audit_matrix_closure(self.initial, changed)
        for mutation in ("extra", "missing", "truncated", "matrix", "conflict", "counter"):
            changed = deepcopy(self.result)
            if mutation == "extra":
                changed["trace"][0]["extra"] = 0
            elif mutation == "missing":
                del changed["trace"][0]["removed"]
            elif mutation == "truncated":
                changed["trace"].pop()
            elif mutation == "matrix":
                changed["relations"][0][0] = 0x21
            elif mutation == "conflict":
                changed["conflict"] = 0
            else:
                changed["revisions"] = True
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                closure.audit_matrix_closure(self.initial, changed)

    def test_reject_no_change_trace_and_trace_after_conflict(self):
        forged = deepcopy(self.result)
        step = forged["trace"][0]
        step["after"], step["removed"] = step["before"], 0
        with self.assertRaisesRegex(AssertionError, "strict set composition"):
            closure.audit_matrix_closure(self.initial, forged)
        conflict = closure.close_matrix([[0]])
        conflict["trace"] = [deepcopy(self.result["trace"][0])]
        conflict["revisions"] = 1
        with self.assertRaisesRegex(AssertionError, "after a conflict"):
            closure.audit_matrix_closure([[0]], conflict)

    def test_revision_counter_is_only_a_lower_bound_not_exact_queue_replay(self):
        changed = deepcopy(self.result)
        changed["revisions"] += 1000
        checked = closure.audit_matrix_closure(self.initial, changed)
        self.assertEqual(checked["attempted_revision_telemetry"], "lower_bound_checked_not_worklist_replayed")
        changed["revisions"] = len(changed["trace"]) - 1
        with self.assertRaises(AssertionError):
            closure.audit_matrix_closure(self.initial, changed)

    def test_all_initial_assignments_survive_closure(self):
        # This independent enumeration is a posterior audit, never a choice input.
        preserved = 0
        for colors in product(range(1, 5), repeat=2):
            if all(self.initial[i][j] & (1 << (4 * (colors[i] - 1) + colors[j] - 1))
                   for i, j in product(range(2), repeat=2)):
                preserved += 1
                self.assertTrue(all(self.result["relations"][i][j]
                    & (1 << (4 * (colors[i] - 1) + colors[j] - 1))
                    for i, j in product(range(2), repeat=2)))
        self.assertEqual(preserved, 1)


class ScopedNogoodClosureTests(unittest.TestCase):
    """The odd bipyramid is a development fixture, not production improvement."""

    @classmethod
    def setUpClass(cls):
        """Generate all structural targets before any posterior enumeration."""
        cls.document = pentagonal_bipyramid()
        cls.scope = scoped.make_scope(cls.document, commitments={"v0": 1})
        cls.base = scoped.prepare_scope(cls.scope)
        cls.probes = [scoped.probe_pair(cls.base, pair) for pair in scoped.candidate_pairs(cls.base)]
        cls.learned = [record for record in cls.probes if record["status"] == "learned"]
        cls.evidence = closure.propagate_scoped_nogoods(cls.base, cls.learned)

    def test_checked_pairs_enable_domain_deletions_and_preserve_all_raw_solutions(self):
        self.assertEqual(len(self.probes), 120)
        self.assertEqual(len(self.learned), 30)
        self.assertEqual(self.base["outcome"]["domains"][1], [1, 2, 3, 4])
        self.assertEqual(self.evidence["domains"][1], [1])
        self.assertEqual(self.evidence["status"], "underdetermined")
        self.assertGreater(len(self.evidence["closure"]["trace"]), 0)
        # Raw edges and explicit commitment alone define the reference set.
        legal = 0
        sides = self.document["sides"]
        for colors in product(range(1, 5), repeat=7):
            fixed = dict(zip(sides, colors))
            if fixed["v0"] != 1 or any(fixed[line["left"]] == fixed[line["right"]]
                                     for line in self.document["lines"]):
                continue
            legal += 1
            for matrix in (self.evidence["overlay"]["relations"], self.evidence["closure"]["relations"]):
                self.assertTrue(all(matrix[i][j] & (1 << (4 * (colors[i] - 1) + colors[j] - 1))
                                    for i, j in product(range(7), repeat=2)))
            self.assertTrue(all(color in self.evidence["domains"][i] for i, color in enumerate(colors)))
        self.assertEqual(legal, 30)

    def test_empty_nogood_list_leaves_already_closed_base_unchanged(self):
        result = closure.propagate_scoped_nogoods(self.base, [])
        self.assertEqual(result["closure"]["relations"], self.base["outcome"]["relations"])
        self.assertEqual(result["domains"], self.base["outcome"]["domains"])
        self.assertEqual(result["closure"]["trace"], [])

    def test_reject_tampered_overlay_domains_clauses_transpose_and_projection(self):
        for mutation in ("domains", "clauses", "transpose", "base_hash", "status", "projection"):
            changed = deepcopy(self.evidence)
            if mutation == "domains":
                changed["overlay"]["domains"][1] = [1]
            elif mutation == "clauses":
                changed["overlay"]["clauses"][0]["proof_sha256"] = "0" * 64
            elif mutation == "transpose":
                changed["overlay"]["relations"][1][2] ^= 1
            elif mutation == "base_hash":
                changed["overlay"]["base_sha256"] = "0" * 64
            elif mutation == "status":
                changed["status"] = "solved"
            else:
                changed["domains"][1] = [1, 2]
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                closure.audit_scoped_nogoods(changed)

    def test_reject_missing_duplicate_inconclusive_and_forged_records(self):
        for mutation in ("missing", "duplicate", "inconclusive", "forged"):
            changed = deepcopy(self.evidence)
            if mutation == "missing":
                changed["records"].pop()
            elif mutation == "duplicate":
                changed["records"].append(deepcopy(changed["records"][0]))
            elif mutation == "inconclusive":
                changed["records"].append(deepcopy(next(p for p in self.probes if p["status"] == "inconclusive")))
            else:
                changed["records"][0]["pair"][0][1] = True
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                closure.audit_scoped_nogoods(changed)

    def test_exact_scope_rejects_role_switch_strengthening_and_changed_commitment(self):
        scopes = [scoped.make_scope(self.document, assumptions={"v0": 1}),
                  scoped.make_scope(self.document, commitments={"v0": 1, "v1": 1}),
                  scoped.make_scope(self.document, commitments={"v0": 2})]
        for scope in scopes:
            with self.subTest(scope=scope["scope_sha256"]), self.assertRaises(AssertionError):
                closure.audit_scoped_nogoods(self.evidence, scope)

    def test_reject_extra_schema_fields_and_float_or_boolean_evidence(self):
        for mutation in ("field", "version", "float", "counter", "cycle"):
            changed = deepcopy(self.evidence)
            if mutation == "field":
                changed["unproved"] = True
            elif mutation == "version":
                changed["version"] = "other"
            elif mutation == "float":
                changed["closure"]["revisions"] = 1.0
            elif mutation == "counter":
                changed["closure"]["revisions"] = True
            else:
                changed["records"].append(changed)
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                closure.audit_scoped_nogoods(changed)

    def test_audit_calls_no_producer_detector_overlay_composer_or_oracle_alias(self):
        # Legacy imports include producer/oracle aliases; disable every loaded
        # relevant alias so matching saved evidence cannot be regenerated.
        forbidden = ("relation_closure", "compose", "transpose", "close_matrix", "apply_nogoods",
                     "prepare_scope", "probe_pair", "propagate_scoped_nogoods", "propagate_contacts",
                     "propagate_owned_contacts", "propagate_diamond_contacts", "propagate_wheel_contacts",
                     "find_triangle_saturations", "find_triangle_saturations_prefilter",
                     "find_conditional_diamonds", "solve_exact", "verify_exact_result")
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if module is not None and name.startswith(("scripts.", "fourcolor.")):
                    for attribute in forbidden:
                        if hasattr(module, attribute):
                            stack.enter_context(patch.object(module, attribute,
                                side_effect=AssertionError("producer/detector/oracle feedback forbidden")))
            checked = closure.audit_scoped_nogoods(self.evidence, self.scope)
        self.assertTrue(checked["passed"])
        self.assertEqual(checked["producer_runs"], 0)
        self.assertEqual(checked["oracle_searches"], 0)

    def test_outputs_and_inputs_are_independent_snapshots(self):
        base, records = deepcopy(self.base), deepcopy(self.learned)
        result = closure.propagate_scoped_nogoods(base, records)
        self.assertEqual(base, self.base)
        self.assertEqual(records, self.learned)
        result["base"]["document"]["sides"].clear()
        result["records"][0]["pair"].clear()
        result["overlay"]["relations"][0].clear()
        result["domains"][0].clear()
        self.assertEqual(base, self.base)
        self.assertEqual(records, self.learned)

    def test_solved_raw_scope_checks_physical_edges_and_literal_anchors(self):
        document = {"sides": ["a", "b"], "lines": [
            {"id": "e", "left": "a", "right": "b", "kind": "separator"}],
            "anchors": {"a": 1, "b": 2}}
        base = scoped.prepare_scope(scoped.make_scope(document))
        result = closure.propagate_scoped_nogoods(base, [])
        self.assertEqual(result["status"], "solved")
        self.assertEqual(result["domains"], [[1], [2]])


if __name__ == "__main__":
    unittest.main()
