"""Re-run both October certificate checks without overwriting frozen receipts.

Run from the repository root after obtaining the cited external PDF. All 362
original source bindings remain mandatory. Only the output sink changes.
"""

from hashlib import sha256
import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "outputs"
REVIEW = OUT / "safe-commit-obstacle-path-independent-review-2026-10-18.py"
REVIEW_HASH = "eb4554e501a16b3361f45737fdf4b3d3787a6b44a7e0004ae5a8ebd0aceed994"


def main():
    """Capture the old review in memory, comparing all fields except elapsed time."""
    if sha256(REVIEW.read_bytes()).hexdigest() != REVIEW_HASH:
        raise ValueError("October reviewer source has changed")
    if not (OUT / "safe-commit-havel-source-2026-10-18.pdf").is_file():
        raise FileNotFoundError("See docs/OCTOBER_EVIDENCE-2026-12-22.md for the external PDF")
    module = runpy.run_path(str(REVIEW))
    seen = []

    def compare(path, actual):
        """Preserve the original save target and compare with its complete record."""
        expected = json.loads(path.read_bytes())
        if path.name.endswith("-structural-review.json"):
            for result in (actual, expected):
                for row in result["records"]:
                    if not 0 <= row.pop("seconds") < float("inf"):
                        raise ValueError("invalid structural timing")
        if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("replay disagrees with " + path.name)
        seen.append(path.name)

    # run_path returns a copy of the dictionary. Patch the shared execution
    # namespace of this invocation only. No input or hash check is replaced.
    module["data_review"].__globals__["save"] = compare
    module["data_review"]()
    module["structural_review"]()
    if seen != ["safe-commit-obstacle-path-2026-10-18-" + stage + "-review.json"
                for stage in ("independent", "structural")]:
        raise ValueError("missing or unexpected reviewer output")
    print(json.dumps({"matched": seen, "excluded_fields": ["structural records[].seconds"]}))


if __name__ == "__main__":
    main()
