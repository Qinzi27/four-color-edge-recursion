"""Sound inference, exact scope binding, and isolation controls for binary nogoods."""

from contextlib import ExitStack
from copy import deepcopy
from itertools import combinations, product
import sys
import unittest
from unittest.mock import patch

from scripts import quaternary_scoped_nogoods as nogoods


def make_document(sides, edges=(), **extra):
    """Create explicit physical separators, never a target coloring or oracle hint."""
    return {"sides": list(sides), "lines": [
        {"id": f"e{i}", "left": a, "right": b, "kind": "separator"}
        for i, (a, b) in enumerate(edges)], **extra}


def bipyramid_document():
    """Two apices share a three-vertex triangle and must have the same name.

    This is a small planar contact graph. The inner propagator initially keeps
    unequal apex pairs; its conditional refutation can expose their exclusion.
    The frozen outer producer already has a separate equality rule for this
    configuration, so this fixture makes no production-performance claim.
    """
    return make_document(["A", "B", "C", "U", "V"],
                         list(combinations(["A", "B", "C"], 2))
                         + [(base, apex) for base in ("A", "B", "C") for apex in ("U", "V")])


def legal_assignments(document):
    """Independent tiny raw-edge enumeration, used only after producing evidence."""
    sides = document["sides"]
    for colors in product((1, 2, 3, 4), repeat=len(sides)):
        assignment = dict(zip(sides, colors))
        if (all(assignment[side] == color for side, color in document.get("anchors", {}).items())
                and all(line["kind"] == "bridge" or assignment[line["left"]] != assignment[line["right"]]
                        for line in document["lines"])):
            yield assignment


class ScopedNogoodTests(unittest.TestCase):
    """Each replay uses raw scope plus the two discharged hypothetical literals."""

    @classmethod
    def setUpClass(cls):
        """Cache immutable reference evidence; each mutation test copies it first."""
        cls.document = bipyramid_document()
        cls.scope = nogoods.make_scope(cls.document)
        cls.base = nogoods.prepare_scope(cls.scope)
        cls.pair = [["U", 1], ["V", 2]]
        cls.record = nogoods.probe_pair(cls.base, cls.pair)

    def test_joint_refutation_preserves_every_complete_raw_solution(self):
        self.assertEqual(self.record["status"], "learned")
        self.assertEqual(self.record["trial_outcome"]["status"], "conflict")
        overlay = nogoods.apply_nogoods(self.base, [self.record])
        # Enumeration does not choose the pair or provide any producer input.
        solutions = list(legal_assignments(self.document))
        self.assertEqual(len(solutions), 24)
        self.assertTrue(any(s["U"] == 1 for s in solutions))
        self.assertTrue(any(s["V"] == 2 for s in solutions))
        self.assertFalse(any(s["U"] == 1 and s["V"] == 2 for s in solutions))
        for solution in solutions:
            for i, left in enumerate(self.document["sides"]):
                for j, right in enumerate(self.document["sides"]):
                    bit = 1 << (4 * (solution[left] - 1) + solution[right] - 1)
                    self.assertTrue(overlay["relations"][i][j] & bit)

    def test_overlay_changes_only_pair_and_transpose_without_domain_pruning(self):
        before = deepcopy(self.base)
        overlay = nogoods.apply_nogoods(self.base, [self.record])
        expected = deepcopy(self.base["outcome"]["relations"])
        expected[3][4] &= ~(1 << 1)
        expected[4][3] &= ~(1 << 4)
        self.assertEqual(overlay["relations"], expected)
        self.assertEqual(overlay["domains"], self.base["outcome"]["domains"])
        self.assertEqual(self.base, before)
        self.assertEqual(overlay["clauses"][0]["pair"], self.pair)
        self.assertEqual(len(overlay["clauses"][0]["proof_sha256"]), 64)
        overlay["domains"][0].clear()
        overlay["relations"][0].clear()
        overlay["scope"]["document"]["sides"].clear()
        self.assertEqual(self.base, before)

    def test_target_inventory_is_structural_canonical_and_low_name_first(self):
        pairs = nogoods.candidate_pairs(self.base)
        self.assertEqual(len(pairs), 124)
        self.assertEqual(pairs[:4], [[["A", 1], ["B", 2]], [["A", 1], ["B", 3]],
                                     [["A", 1], ["B", 4]], [["A", 2], ["B", 1]]])
        self.assertIn(self.pair, pairs)
        self.assertEqual(pairs[-1], [["U", 4], ["V", 4]])

    def test_nonconflict_is_inconclusive_and_cannot_be_applied(self):
        supported = nogoods.probe_pair(self.base, [["U", 1], ["V", 1]])
        self.assertEqual(supported["status"], "inconclusive")
        self.assertEqual(nogoods.verify_probe(supported, self.scope)["status"], "inconclusive")
        with self.assertRaisesRegex(AssertionError, "only checked refutations"):
            nogoods.apply_nogoods(self.base, [supported])

    def test_deleted_triangle_edge_changes_scope_and_supports_old_pair(self):
        document = deepcopy(self.document)
        document["lines"].pop(0)
        scope = nogoods.make_scope(document)
        with self.assertRaisesRegex(AssertionError, "expected scope"):
            nogoods.verify_probe(self.record, scope)
        base = nogoods.prepare_scope(scope)
        trial = nogoods.probe_pair(base, self.pair)
        self.assertEqual(trial["status"], "inconclusive")
        self.assertTrue(any(s["U"] == 1 and s["V"] == 2 for s in legal_assignments(document)))

    def test_exact_scope_rejects_added_literals_order_ids_points_and_bridges(self):
        changed = []
        changed.append(nogoods.make_scope(self.document, commitments={"A": 1}))
        changed.append(nogoods.make_scope(self.document, assumptions={"A": 1}))
        for kind in ("side_order", "line_order", "line_id", "point", "bridge"):
            document = deepcopy(self.document)
            if kind == "side_order":
                document["sides"].reverse()
            elif kind == "line_order":
                document["lines"].reverse()
            elif kind == "line_id":
                document["lines"][0]["id"] = "renamed"
            elif kind == "point":
                document["point_contacts"] = [{"sides": ["U", "V"]}]
            else:
                document["lines"].append({"id": "bridge", "left": "U", "right": "U", "kind": "bridge"})
            changed.append(nogoods.make_scope(document))
        for scope in changed:
            with self.subTest(scope=scope), self.assertRaises(AssertionError):
                nogoods.verify_probe(self.record, scope)

    def test_commitment_and_temporary_assumption_roles_cannot_be_exchanged(self):
        raw = make_document(["A", "B", "C"], [("A", "B")])
        scope = nogoods.make_scope(raw, commitments={"C": 1})
        base = nogoods.prepare_scope(scope)
        record = nogoods.probe_pair(base, [["A", 1], ["B", 2]])
        changed = nogoods.make_scope(raw, assumptions={"C": 1})
        self.assertEqual(base["document"], nogoods.prepare_scope(changed)["document"])
        with self.assertRaisesRegex(AssertionError, "expected scope"):
            nogoods.verify_probe(record, changed)

    def test_learned_clause_with_nonempty_scope_cannot_drop_or_promote_its_premise(self):
        # An attached leaf F fixes a genuine domain restriction on apex A.
        # The committed literal belongs to S; the tested A/E literals do not.
        raw = make_document(["A", "B", "C", "D", "E", "F"],
                            list(combinations(["B", "C", "D"], 2))
                            + [(apex, vertex) for apex in ("A", "E") for vertex in ("B", "C", "D")]
                            + [("A", "F")])
        scope = nogoods.make_scope(raw, commitments={"F": 4})
        base = nogoods.prepare_scope(scope)
        pair = [["A", 1], ["E", 2]]
        self.assertEqual(base["outcome"]["domains"][0], [1, 2, 3])
        record = nogoods.probe_pair(base, pair)
        self.assertEqual(record["status"], "learned")
        self.assertTrue(nogoods.verify_probe(record, scope)["passed"])
        overlay = nogoods.apply_nogoods(base, [record])
        solutions = list(legal_assignments(base["document"]))
        self.assertTrue(solutions)
        self.assertTrue(all(solution["A"] == solution["E"] for solution in solutions))
        self.assertEqual(overlay["scope"]["commitments"], {"F": 4})
        for changed in (nogoods.make_scope(raw),
                        nogoods.make_scope(raw, assumptions={"F": 4}),
                        nogoods.make_scope(raw, commitments={"F": 3}),
                        nogoods.make_scope(raw, commitments={"F": 4, "A": 1})):
            with self.subTest(scope=changed), self.assertRaisesRegex(AssertionError, "expected scope"):
                nogoods.verify_probe(record, changed)

    def test_raw_derived_premises_invalid_literal_types_and_conflicts_are_rejected(self):
        for field, value in (("states", {"A": "0111"}), ("equal_names", [["U", "V"]]),
                             ("different_names", [["U", "V"]])):
            document = deepcopy(self.document)
            document[field] = value
            with self.subTest(field=field), self.assertRaises(AssertionError):
                nogoods.make_scope(document)
        for color in (True, 1.0, "1", 0, 5):
            with self.subTest(color=color), self.assertRaises(AssertionError):
                nogoods.make_scope(self.document, commitments={"A": color})
        document = deepcopy(self.document)
        document["anchors"] = {"A": 1}
        with self.assertRaisesRegex(AssertionError, "contradictory literal"):
            nogoods.make_scope(document, commitments={"A": 2})
        with self.assertRaisesRegex(AssertionError, "contradictory literal"):
            nogoods.make_scope(self.document, commitments={"A": 1}, assumptions={"A": 2})
        with self.assertRaises(AssertionError):
            nogoods.make_scope(self.document, assumptions={"unknown": 1})

    def test_compatible_overlapping_roles_and_empty_legacy_containers(self):
        document = make_document(["A", "B", "C"], [("A", "B")],
                                 anchors={"A": 1}, states={}, equal_names=[], different_names=[])
        scope = nogoods.make_scope(document, commitments={"A": 1}, assumptions={"A": 1})
        base = nogoods.prepare_scope(scope)
        self.assertEqual(base["document"]["anchors"], {"A": 1})
        self.assertNotIn("different_names", base["document"])
        self.assertIn("different_names", base["scope"]["document"])
        self.assertTrue(all(pair[0][0] != "A" and pair[1][0] != "A"
                            for pair in nogoods.candidate_pairs(base)))

    def test_preexisting_conflict_cannot_learn_vacuously(self):
        document = make_document(["A", "B", "C", "D"], [("A", "B")], anchors={"A": 1, "B": 1})
        base = nogoods.prepare_scope(nogoods.make_scope(document))
        self.assertEqual(base["outcome"]["status"], "conflict")
        for operation in (lambda: nogoods.candidate_pairs(base),
                          lambda: nogoods.probe_pair(base, [["C", 1], ["D", 2]]),
                          lambda: nogoods.apply_nogoods(base, [])):
            with self.assertRaisesRegex(AssertionError, "preexisting structural conflict"):
                operation()

    def test_pair_requires_literal_names_distinct_unresolved_sides_and_allowed_relation(self):
        for pair in ([["V", 2], ["U", 1]], [["U", 1], ["U", 2]],
                     [["U", True], ["V", 2]], [["U", 1.0], ["V", 2]],
                     [["missing", 1], ["V", 2]], [["A", 1], ["B", 1]]):
            with self.subTest(pair=pair), self.assertRaises(AssertionError):
                nogoods.probe_pair(self.base, pair)
        solved = nogoods.prepare_scope(nogoods.make_scope(
            make_document(["A", "B"], [("A", "B")], anchors={"A": 1, "B": 2})))
        self.assertEqual(nogoods.candidate_pairs(solved), [])
        with self.assertRaisesRegex(AssertionError, "unanchored and unresolved"):
            nogoods.probe_pair(solved, [["A", 1], ["B", 2]])

    def test_replay_rejects_forged_status_scope_hash_extra_fields_and_trace(self):
        for kind in ("status", "scope_hash", "extra_probe", "extra_base", "extra_scope", "trial_anchor", "trace"):
            record = deepcopy(self.record)
            if kind == "status":
                record["status"] = "inconclusive"
            elif kind == "scope_hash":
                record["base"]["scope"]["scope_sha256"] = "0" * 64
            elif kind == "extra_probe":
                record["extra"] = 0
            elif kind == "extra_base":
                record["base"]["extra"] = 0
            elif kind == "extra_scope":
                record["base"]["scope"]["extra"] = 0
            elif kind == "trial_anchor":
                record["trial_document"]["anchors"]["U"] = True
            else:
                record["trial_outcome"]["domains"][0] = [True]
            with self.subTest(kind=kind), self.assertRaises(AssertionError):
                nogoods.verify_probe(record, self.scope)

    def test_duplicate_proofs_and_nonidentical_original_bases_are_rejected(self):
        with self.assertRaisesRegex(AssertionError, "duplicate forbidden pair"):
            nogoods.apply_nogoods(self.base, [self.record, deepcopy(self.record)])
        changed = deepcopy(self.record)
        # An unrelated alternate scope is rejected before it can become an overlay.
        changed["base"]["scope"] = nogoods.make_scope(self.document, commitments={"A": 1})
        with self.assertRaises(AssertionError):
            nogoods.apply_nogoods(self.base, [changed])

    def test_input_scope_base_pair_and_output_are_snapshots(self):
        document = deepcopy(self.document)
        commitments, assumptions = {}, {}
        scope = nogoods.make_scope(document, commitments, assumptions)
        document["sides"].clear()
        commitments["A"] = 1
        assumptions["A"] = 2
        self.assertEqual(scope, self.scope)
        base = nogoods.prepare_scope(scope)
        scope["document"]["sides"].clear()
        self.assertEqual(base, self.base)
        pair = deepcopy(self.pair)
        record = nogoods.probe_pair(base, pair)
        pair[0][1] = 4
        base["outcome"]["domains"][0].clear()
        self.assertEqual(record, self.record)

    def test_bridge_and_point_contact_do_not_create_inequality(self):
        document = make_document(["A", "B"], point_contacts=[{"sides": ["A", "B"]}])
        document["lines"].append({"id": "b", "left": "A", "right": "A", "kind": "bridge"})
        base = nogoods.prepare_scope(nogoods.make_scope(document))
        self.assertEqual(len(nogoods.candidate_pairs(base)), 16)
        self.assertEqual(nogoods.probe_pair(base, [["A", 1], ["B", 1]])["status"], "inconclusive")

    def test_producer_and_replay_never_call_any_imported_oracle_alias(self):
        # Existing checker modules transitively import oracle functions. Guard
        # every loaded scripts.* alias rather than just the source namespace.
        with ExitStack() as stack:
            for name, module in list(sys.modules.items()):
                if module is not None and name.startswith("scripts."):
                    for attribute in ("solve_exact", "verify_exact_result"):
                        if hasattr(module, attribute):
                            stack.enter_context(patch.object(module, attribute,
                                side_effect=AssertionError("oracle feedback forbidden")))
            base = nogoods.prepare_scope(self.scope)
            record = nogoods.probe_pair(base, self.pair)
            # The certificate checker and overlay also work with their producer
            # disabled: replay is independent of generating a matching answer.
            with patch.object(nogoods, "propagate_owned_contacts",
                              side_effect=AssertionError("producer replay forbidden")):
                self.assertTrue(nogoods.verify_probe(record, self.scope)["passed"])
                self.assertEqual(len(nogoods.apply_nogoods(base, [record])["clauses"]), 1)


if __name__ == "__main__":
    unittest.main()
