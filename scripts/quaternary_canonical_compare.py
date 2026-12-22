"""Reuse one frozen JSON expectation without weakening full-output comparison.

The supported domain is the finite, UTF-8-encodable data accepted by Python's
standard JSON encoder with ``sort_keys=True``. It includes tuple/list equivalence
and the encoder's supported dictionary keys; mixed keys that cannot be sorted
remain unsupported. No Unicode normalization or numeric coercion is performed.
The encoder itself rejects unsupported values, cycles and nonfinite numbers;
UTF-8 encoding rejects lone surrogate code points. These errors propagate at
construction (expected value) or comparison (actual value), before any success.

This is a per-comparison-group snapshot, not a global/object-identity cache.
Successful equality always compares complete bytes. SHA-256 is a portable
receipt derived from those same bytes and never substitutes for equality.
"""

from hashlib import sha256
import json

from scripts.validate_quaternary_triangle_saturation_prefilter import EquivalenceMismatch


def canonical_bytes(value):
    """Serialize once using the frozen digest format, rejecting invalid numbers.

    Deliberately avoid a second tree traversal for validation: JSON's encoder
    supplies the same type/key/sorting restrictions as the existing comparator.
    ``allow_nan=False`` is stricter than the old digest and matches old ``same``.
    """
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8")


class FrozenJSONExpectation:
    """Own an immutable serialized expectation across a small group of calls."""

    __slots__ = ("_expected_bytes", "_expected_sha256")

    def __init__(self, expected):
        """Freeze bytes once; later mutation of the source cannot alter evidence."""
        self._expected_bytes = canonical_bytes(expected)
        self._expected_sha256 = sha256(self._expected_bytes).hexdigest()

    @property
    def sha256(self):
        """Return the unchanged legacy-format digest of the frozen expectation."""
        return self._expected_sha256

    def compare(self, actual, context):
        """Require complete-byte equality and return the actual byte digest.

        Reconstruct mismatch evidence only on failure, so both full values refer
        to the bytes compared even if the caller later mutates its Python data.
        JSON tuple/list and key normalization are the encoder's existing rules.
        """
        actual_bytes = canonical_bytes(actual)
        if actual_bytes != self._expected_bytes:
            raise EquivalenceMismatch(json.loads(self._expected_bytes),
                                      json.loads(actual_bytes), context)
        return sha256(actual_bytes).hexdigest()
