"""Synthetic equivalence and serialization-count checks, without corpus runs."""

from copy import deepcopy
from hashlib import sha256
import json
import unittest
from unittest.mock import patch

from scripts.check_quaternary_reachability_artifacts import same
from scripts.quaternary_canonical_compare import FrozenJSONExpectation, canonical_bytes
from scripts.validate_global_restart import digest
from scripts.validate_quaternary_triangle_saturation_prefilter import EquivalenceMismatch


class CanonicalCompareTests(unittest.TestCase):
    """Protect strict JSON identity, frozen evidence and fail-closed boundaries."""

    def test_exact_legacy_digest_format(self):
        value = {"z": [True, None, -0.0, 1.0], "汉字": "😀é"}
        expected_bytes = b'{"z":[true,null,-0.0,1.0],"' + "汉字\":\"😀é\"}".encode("utf-8")
        self.assertEqual(canonical_bytes(value), expected_bytes)
        frozen = FrozenJSONExpectation(value)
        self.assertEqual(frozen.sha256, digest(value))
        self.assertEqual(frozen.compare(value, "exact"), digest(value))

    def test_scalar_and_container_pairs_match_old_same(self):
        values = [None, False, True, 0, 1, 0.0, -0.0, 1.0, "1", "é", "e\u0301",
                  "😀", [], (), [1], (1,), {}, {"a": 1}, {"a": 1.0},
                  {"a": [False, {"name": "四"}]}, {"a": None}]
        for expected in values:
            frozen = FrozenJSONExpectation(expected)
            for actual in values:
                with self.subTest(expected=expected, actual=actual):
                    try:
                        same(actual, expected, "old strict JSON")
                    except AssertionError:
                        with self.assertRaises(EquivalenceMismatch):
                            frozen.compare(actual, "new strict JSON")
                    else:
                        self.assertEqual(frozen.compare(actual, "same"), digest(actual))

    def test_bool_integer_float_and_signed_zero_remain_distinct(self):
        for expected, actual in ((True, 1), (False, 0), (1, 1.0), (-0.0, 0.0)):
            with self.subTest(expected=expected, actual=actual):
                with self.assertRaises(EquivalenceMismatch):
                    FrozenJSONExpectation(expected).compare(actual, "numeric identity")

    def test_dictionary_order_does_not_change_identity(self):
        first = {"a": [1, 2], "b": {"x": "四", "y": False}}
        second = {"b": {"y": False, "x": "四"}, "a": [1, 2]}
        self.assertEqual(FrozenJSONExpectation(first).compare(second, "order"), digest(first))

    def test_sequence_order_and_missing_fields_remain_distinct(self):
        for expected, actual in (([1, 2], [2, 1]), ({}, {"field": None}),
                                 ({"nested": {"v": 2}}, {"nested": {"v": 3}})):
            with self.subTest(expected=expected, actual=actual):
                with self.assertRaises(EquivalenceMismatch):
                    FrozenJSONExpectation(expected).compare(actual, "complete content")

    def test_unicode_non_bmp_is_accepted_without_normalization(self):
        value = {"😀": ["四", "é", "e\u0301"]}
        self.assertEqual(FrozenJSONExpectation(value).compare(deepcopy(value), "unicode"), digest(value))
        with self.assertRaises(EquivalenceMismatch):
            FrozenJSONExpectation("é").compare("e\u0301", "not normalized")

    def test_surrogates_are_rejected_at_both_boundaries(self):
        for value in ("\ud800", "\udfff", "\ud83d\ude00", {"\ud800": 1}, {"x": "\ud800"}):
            with self.subTest(value=ascii(value)):
                with self.assertRaises(UnicodeEncodeError):
                    FrozenJSONExpectation(value)
                with self.assertRaises(UnicodeEncodeError):
                    FrozenJSONExpectation(None).compare(value, "invalid UTF-8")

    def test_nonfinite_numbers_fail_before_success(self):
        for number in (float("nan"), float("inf"), -float("inf")):
            for value in (number, {"nested": [number]}, {number: "key"}):
                with self.subTest(value=value):
                    with self.assertRaises(ValueError):
                        FrozenJSONExpectation(value)
                    with self.assertRaises(ValueError):
                        FrozenJSONExpectation(None).compare(value, "nonfinite")

    def test_cycles_fail_before_success(self):
        value = []
        value.append(value)
        with self.assertRaisesRegex(ValueError, "Circular"):
            FrozenJSONExpectation(value)
        with self.assertRaisesRegex(ValueError, "Circular"):
            FrozenJSONExpectation(None).compare(value, "cycle")

    def test_unsupported_value_types_fail_before_success(self):
        for value in ({1, 2}, b"bytes", complex(1, 2), object(), {("tuple",): 1}):
            with self.subTest(type=type(value).__name__):
                with self.assertRaises(TypeError):
                    FrozenJSONExpectation(value)
                with self.assertRaises(TypeError):
                    FrozenJSONExpectation(None).compare(value, "unsupported")

    def test_dictionary_key_rules_follow_standard_encoder(self):
        for expected, actual in (({1: "v"}, {"1": "v"}),
                                 ({None: "v"}, {"null": "v"}),
                                 ({False: "v"}, {"false": "v"})):
            with self.subTest(expected=expected):
                same(actual, expected, "legacy key coercion")
                self.assertEqual(FrozenJSONExpectation(expected).compare(actual, "key"), digest(expected))
        with self.assertRaises(TypeError):
            FrozenJSONExpectation({1: "a", "2": "b"})

    def test_tuple_list_equivalence_is_preserved(self):
        expected = {"tree": ([1, 2], (3, None))}
        actual = {"tree": [[1, 2], [3, None]]}
        same(actual, expected, "legacy sequences")
        self.assertEqual(FrozenJSONExpectation(expected).compare(actual, "sequences"), digest(actual))

    def test_expectation_mutation_cannot_change_comparison_or_evidence(self):
        source = {"phases": [{"domain": [1, 2], "relation": "NEQ"}]}
        original = deepcopy(source)
        frozen = FrozenJSONExpectation(source)
        original_hash = frozen.sha256
        source["phases"][0]["domain"].append(3)
        self.assertEqual(frozen.compare(original, "original"), original_hash)
        with self.assertRaises(EquivalenceMismatch) as caught:
            frozen.compare(source, {"phase": 0})
        self.assertEqual(caught.exception.evidence, {
            "expected": original, "actual": source, "context": {"phase": 0}})
        source["phases"].clear()
        self.assertEqual(caught.exception.evidence["expected"], original)
        self.assertEqual(caught.exception.evidence["actual"]["phases"][0]["domain"], [1, 2, 3])
        self.assertEqual(frozen.sha256, original_hash)

    def test_mismatch_evidence_does_not_share_expected_mutable_containers(self):
        frozen = FrozenJSONExpectation({"values": [1]})
        with self.assertRaises(EquivalenceMismatch) as first:
            frozen.compare({"values": [2]}, "first")
        first.exception.evidence["expected"]["values"].clear()
        with self.assertRaises(EquivalenceMismatch) as second:
            frozen.compare({"values": [3]}, "second")
        self.assertEqual(second.exception.evidence["expected"], {"values": [1]})

    def test_mismatch_retains_original_exception_type_fields_and_context(self):
        context = {"repeat": 1, "implementation": "owned"}
        with self.assertRaises(EquivalenceMismatch) as caught:
            FrozenJSONExpectation({"all": [1, {"nested": "old"}]}).compare(
                {"all": [1, {"nested": "new"}]}, context)
        self.assertIs(type(caught.exception), EquivalenceMismatch)
        self.assertEqual(set(caught.exception.evidence), {"expected", "actual", "context"})
        self.assertIs(caught.exception.evidence["context"], context)
        self.assertIn("full output equivalence failed", str(caught.exception))

    def test_hash_collision_cannot_replace_full_byte_comparison(self):
        class Collision:
            """Return one fake hash for every byte string to stress the gate."""
            def hexdigest(self):
                """Deliberately collide unlike inputs without altering their bytes."""
                return "0" * 64
        with patch("scripts.quaternary_canonical_compare.sha256", return_value=Collision()):
            frozen = FrozenJSONExpectation({"value": 1})
            self.assertEqual(frozen.compare({"value": 1}, "equal"), "0" * 64)
            with self.assertRaises(EquivalenceMismatch):
                frozen.compare({"value": 2}, "different despite hash collision")

    def test_four_output_group_serializes_large_values_thirteen_to_five_times(self):
        expected = {"phases": [{"domain": [1, 2, 3], "name": "四😀"}]}
        outcomes = [deepcopy(expected) for _ in range(4)]
        with patch("scripts.quaternary_canonical_compare.json.dumps", wraps=json.dumps) as dumps:
            expected_hash = digest(expected)
            for actual in outcomes:
                same(actual, expected, "old complete equality")
                self.assertEqual(digest(actual), expected_hash)
            self.assertEqual(dumps.call_count, 13)
        with patch("scripts.quaternary_canonical_compare.json.dumps", wraps=json.dumps) as dumps:
            frozen = FrozenJSONExpectation(expected)
            for actual in outcomes:
                self.assertEqual(frozen.compare(actual, "new complete equality"), frozen.sha256)
            self.assertEqual(dumps.call_count, 5)

    def test_every_returned_digest_is_from_the_compared_actual_bytes(self):
        value = {"nested": [1, False, "😀"]}
        original = sha256
        with patch("scripts.quaternary_canonical_compare.sha256", wraps=original) as hashing:
            frozen = FrozenJSONExpectation(value)
            frozen.compare(deepcopy(value), "hash input")
        self.assertEqual(hashing.call_count, 2)
        self.assertEqual(hashing.call_args_list[0].args, (canonical_bytes(value),))
        self.assertEqual(hashing.call_args_list[1].args, (canonical_bytes(value),))


if __name__ == "__main__":
    unittest.main()
