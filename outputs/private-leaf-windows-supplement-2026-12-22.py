"""Diagnose the hard-link errors separately using Windows no-clobber rename.

Run only in a fresh Python process. This never changes frozen sources, the
reported native test results, or the solver. It does not test hard links.
"""
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import platform
import sys
import unittest
from uuid import uuid4


HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))


def main():
    """Exercise all blocked test methods with a Windows-only publication step."""
    if os.name != "nt":
        raise RuntimeError("On POSIX rename can replace an existing target")
    plan = HERE.with_suffix(".plan.json")
    spec = json.loads(plan.read_bytes())
    for name, expected in spec["sources"].items():
        if sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError("source mismatch: " + name)
    from scripts import validate_quaternary_triangle_saturation_support as support
    from scripts import validate
    calls = 0

    def windows_publish(path, payload):
        """Close the same-directory pending file before exclusive publication."""
        nonlocal calls
        calls += 1
        path.parent.mkdir(parents=True, exist_ok=True)
        pending = path.parent / (".pending-" + uuid4().hex + "-" + path.name)
        support.write_report(pending, payload)
        os.rename(pending, path)

    # Limit the substitution to this one process before importing the runners
    # which bind write_atomic by name. All other library functions stay native.
    support.write_atomic = windows_publish
    labels = list(spec["test_error_counts"])
    suite = unittest.defaultTestLoader.loadTestsFromNames(labels)
    stream = StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    print(stream.getvalue())
    passed = (result.wasSuccessful() and not result.skipped and calls > 0
              and result.testsRun == len(labels))
    report = {"plan_sha256": sha256(plan.read_bytes()).hexdigest(),
              "script_sha256": sha256(HERE.read_bytes()).hexdigest(),
              "platform": "Windows", "python": platform.python_version(),
              "method": spec["supplement"], "native_hard_link_verified": False,
              "native_suite_passed": False, "supplement_tests_passed": passed,
              "tests": result.testsRun, "errors": len(result.errors),
              "failures": len(result.failures), "skipped": len(result.skipped),
              "rename_calls_attempted": calls, "seed": validate.SEED,
              "tetrahedron_exhaustive": validate.enumerate_tetrahedron(),
              "series_parallel_repair": validate.enumerate_repair_cases(),
              "recursive_construction": validate.validate_recursive_construction(),
              "precoloring_obstruction": validate.validate_precoloring_obstruction()}
    print(json.dumps(report, indent=2))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
