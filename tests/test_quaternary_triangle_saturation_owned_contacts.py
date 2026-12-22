"""Check owned round snapshots against frozen output and mutable isolation.

All inputs are synthetic controls. No archived experiment, exact oracle, or
production timing runs here. Mutable identity checks target the boundaries
whose safety permits removing precisely one outer-round deep copy.
"""

from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from scripts.quaternary_triangle_saturation_owned_contacts import (
    IMPLEMENTATION_VERSION, MODEL, VERSION, propagate_owned_contacts,
)
from scripts.quaternary_triangle_saturation_prefilter_contacts import propagate_prefilter_contacts
from tests.test_quaternary_triangle_saturation import lifted_document, make_document, triangle_document
from tests.test_quaternary_triangle_saturation_contacts import chain_document, saturation_trial_document


def nested_chain_document():
    """Three triangle rounds, each with a separate two-round conditional EQ."""
    raw = chain_document()
    raw["sides"] += ["D", "E", "F", "G"]
    for i, (a, b) in enumerate([("D", "F"), ("D", "G"), ("E", "F"),
                               ("E", "G"), ("F", "G")]):
        raw["lines"].append({"id": f"nested{i}", "left": a, "right": b, "kind": "separator"})
    raw["states"].update({side: "0111" for side in ["D", "E", "F", "G"]})
    return raw


def mutable_ids(value):
    """Collect every reachable JSON container without counting shared scalars."""
    found, pending = set(), [value]
    while pending:
        item = pending.pop()
        if isinstance(item, (dict, list)) and id(item) not in found:
            found.add(id(item))
            pending.extend(item.values() if isinstance(item, dict) else item)
    return found


def canonical(value):
    """Compare the complete JSON wire value, including bool versus int types."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


class TriangleSaturationOwnedContactTests(unittest.TestCase):
    """Transfer only private newly returned results; preserve public snapshots."""

    def assertIsolated(self, *values):
        """Require pairwise container isolation at declared snapshot boundaries."""
        seen = set()
        for value in values:
            current = mutable_ids(value)
            self.assertFalse(seen.intersection(current), "mutable snapshot alias")
            seen.update(current)

    def test_full_json_and_telemetry_equal_for_all_synthetic_closure_paths(self):
        conflict = saturation_trial_document()
        conflict["anchors"] = {"P": 1}
        fixtures = [triangle_document(),
                    triangle_document(states={s: "0111" for s in ["A", "B", "C"]}),
                    lifted_document(states={s: "0111" for s in ["A", "B", "C"]},
                                    equal_names=[["T", "T2"]]),
                    chain_document(), nested_chain_document(), conflict,
                    make_document(["A"], anchors={"A": 1}),
                    make_document(["A"], states={"A": "0000"})]
        for raw in fixtures:
            with self.subTest(sides=raw["sides"]):
                before, old_log, new_log = deepcopy(raw), [], []
                old = propagate_prefilter_contacts(raw, work_log=old_log)
                new = propagate_owned_contacts(raw, work_log=new_log)
                self.assertEqual(canonical(new), canonical(old))
                self.assertEqual(canonical(new_log), canonical(old_log))
                self.assertEqual(raw, before)
                self.assertEqual(new["model"], MODEL)
                self.assertEqual(new["triangle_saturation"]["version"], VERSION)
                self.assertNotEqual(IMPLEMENTATION_VERSION, VERSION)

    def test_three_round_chain_retains_all_prior_domains_and_documents(self):
        raw = chain_document()
        result = propagate_owned_contacts(raw)
        rounds = result["triangle_saturation"]["rounds"]
        self.assertEqual(len(rounds), 3)
        self.assertEqual([[c["target"] for c in row["triangle_check"]["certificates"]]
                          for row in rounds], [["T"], ["W"], []])
        self.assertEqual(rounds[0]["outcome"]["domains"][4], [1, 2, 3, 4])
        self.assertEqual(rounds[1]["outcome"]["domains"][4], [2, 3, 4])
        self.assertNotIn("T", rounds[0]["document"]["states"])
        self.assertEqual(rounds[1]["document"]["states"]["T"], "2000")
        self.assertNotIn("W", rounds[1]["document"]["states"])
        self.assertEqual(rounds[2]["document"]["states"]["W"], "2000")
        self.assertIsolated(raw, *[row["document"] for row in rounds],
                            *[row["outcome"] for row in rounds])
        other = deepcopy(rounds[1:])
        rounds[0]["document"]["states"]["A"] = "0000"
        rounds[0]["outcome"]["domains"][4].clear()
        self.assertEqual(rounds[1:], other)

    def test_nested_eq_snapshots_remain_local_and_mutually_isolated(self):
        result = propagate_owned_contacts(nested_chain_document())
        outer = result["triangle_saturation"]["rounds"]
        self.assertEqual(len(outer), 3)
        self.assertIsolated(*[row["outcome"] for row in outer])
        for row in outer:
            base = row["outcome"]
            inner = base["conditional_eq"]["rounds"]
            self.assertNotIn("equal_names", row["document"])
            self.assertIn(["D", "E"], base["equal_names"])
            self.assertEqual(len(inner), 2)
            projection = {key: value for key, value in base.items() if key != "conditional_eq"}
            self.assertIsolated(projection, *[part["document"] for part in inner],
                                *[part["outcome"] for part in inner])
        preserved = deepcopy(outer[1:])
        outer[0]["outcome"]["conditional_eq"]["rounds"][0]["outcome"]["domains"][0].clear()
        self.assertEqual(outer[1:], preserved)

    def test_triangle_check_has_no_mutable_alias_with_owned_base_or_document(self):
        result = propagate_owned_contacts(nested_chain_document())
        for row in result["triangle_saturation"]["rounds"]:
            check = row["triangle_check"]
            self.assertIsolated(check, row["outcome"], row["document"])
            base_before, document_before = deepcopy(row["outcome"]), deepcopy(row["document"])
            check["classes"][0].append("modified-check-only")
            check["statistics"]["classes_examined"] = -1
            if check["certificates"]:
                check["certificates"][0]["removed_colors"].append(99)
                check["certificates"][0]["edges"][0].append("modified-check-only")
            self.assertEqual(row["outcome"], base_before)
            self.assertEqual(row["document"], document_before)

    def test_final_projection_is_deeply_isolated_from_historical_last_round(self):
        result = propagate_owned_contacts(nested_chain_document())
        rounds = result["triangle_saturation"]["rounds"]
        projection = {key: value for key, value in result.items() if key != "triangle_saturation"}
        self.assertIsolated(projection, *[row["outcome"] for row in rounds],
                            *[row["document"] for row in rounds])
        before = deepcopy(rounds)
        result["domains"][0].clear()
        result["relations"][0][0] = -1
        result["trace"].append({"modified": True})
        result["conditional_eq"]["rounds"][0]["outcome"]["domains"][0].clear()
        self.assertEqual(rounds, before)

    def test_input_repeated_calls_and_telemetry_do_not_share_mutable_state(self):
        raw = nested_chain_document()
        before, work = deepcopy(raw), [{"caller": "existing"}]
        first = propagate_owned_contacts(raw, work_log=work)
        second = propagate_owned_contacts(raw)
        second_before = deepcopy(second)
        self.assertIsolated(raw, first, second, work)
        self.assertEqual(work[0], {"caller": "existing"})
        first["original_input"]["states"]["A"] = "0000"
        first["triangle_saturation"]["rounds"][0]["document"]["lines"].clear()
        first["domains"][0].clear()
        self.assertEqual(raw, before)
        self.assertEqual(second, second_before)
        raw["lines"].clear()
        self.assertEqual(second, second_before)

    def test_serialization_has_no_cycles_and_retains_top_projection_contract(self):
        for raw in (chain_document(), nested_chain_document(), make_document(["A"], anchors={"A": 1})):
            result = propagate_owned_contacts(raw)
            self.assertEqual(json.loads(canonical(result)), result)
            final = result["triangle_saturation"]["rounds"][-1]
            projected = deepcopy(result)
            projected.pop("triangle_saturation")
            projected["model"] = final["outcome"]["model"]
            projected["original_input"] = final["document"]
            self.assertEqual(canonical(projected), canonical(final["outcome"]))

    def test_exactly_one_direct_copy_is_removed_per_outer_round(self):
        # These mocks wrap each closure's bound deepcopy name only. Counts do
        # not include recursive copy.py work or calls in diamond/wheel layers.
        for raw in (triangle_document(), chain_document(), nested_chain_document(),
                    make_document(["A"], anchors={"A": 1}), make_document(["A"], states={"A": "0000"})):
            with patch("scripts.quaternary_triangle_saturation_prefilter_contacts.deepcopy", wraps=deepcopy) as old_copy:
                old = propagate_prefilter_contacts(raw)
            with patch("scripts.quaternary_triangle_saturation_owned_contacts.deepcopy", wraps=deepcopy) as new_copy:
                new = propagate_owned_contacts(raw)
            rounds = len(new["triangle_saturation"]["rounds"])
            self.assertEqual(canonical(new), canonical(old))
            self.assertEqual(old_copy.call_count, 3 + 2 * rounds)
            self.assertEqual(new_copy.call_count, 3 + rounds)
            self.assertEqual(old_copy.call_count - new_copy.call_count, rounds)

    def test_terminal_paths_skip_detector_and_invalid_inputs_stay_rejected(self):
        for raw, status in ((make_document(["A"], anchors={"A": 1}), "solved"),
                            (make_document(["A"], states={"A": "0000"}), "conflict")):
            work = []
            with patch("scripts.quaternary_triangle_saturation_owned_contacts.find_triangle_saturations_prefilter",
                       side_effect=AssertionError("terminal detector")):
                result = propagate_owned_contacts(raw, work_log=work)
            self.assertEqual(result["status"], status)
            self.assertEqual(work, [])
            self.assertIsNone(result["triangle_saturation"]["rounds"][0]["triangle_check"])
            for invalid in ({}, (), False, 0):
                with self.assertRaisesRegex(ValueError, "work_log"):
                    propagate_owned_contacts(raw, work_log=invalid)
        for raw in (None, make_document(["A"], anchors={"A": True})):
            with self.assertRaises(ValueError): propagate_owned_contacts(raw)

    def test_bounded_progress_guards_remain_unchanged(self):
        raw = triangle_document(states={s: "0111" for s in ["A", "B", "C"]})
        for removed in ([], [2, 2], [2, 3, 4]):
            evidence = {"certificates": [{"target": "T", "removed_colors": removed}]}
            with patch("scripts.quaternary_triangle_saturation_owned_contacts.find_triangle_saturations_prefilter",
                       return_value=evidence):
                with self.assertRaisesRegex(ValueError, "bounded progress"):
                    propagate_owned_contacts(raw)


if __name__ == "__main__":
    unittest.main()
