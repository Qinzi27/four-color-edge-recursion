# Independent replay · 2026-12-28

From the repository root, run `python3 -B -O formal/witness/replay.py`. Python
3.10+ standard library only. SHA-256 pins refer to the gzip files in outputs/.

| Archive | SHA-256 |
|---|---|
| odd-formal-wide-2026-12-28-r1.json.gz | 1ce6f612601ca34dc6b1f9cc189c8ef6f34056ea907cd5fc7684a10b197e3f79 |
| odd-formal-resolution-2026-12-28-r1.json.gz | 03dd4e4ccdd69661bc76b63b067b23b867dfbfb959d2eb41554bee756a9ad5e7 |

Before running the checker, fix its scope to all 25 fixed boards, six
templates, 45 local implications and 39 template release cases. No search,
randomness, symmetry reduction or sample-based acceptance. Limit each
decompression to 16 MiB and the full replay to 120 CPU seconds. An error or
resource limit leaves the verification incomplete.

Read each board from the proof data. Check the exact dimensions, pin totals,
palette budgets, all original clauses, references to earlier facts, return
interfaces, specified targets and every released filling on all edges with
the extra seams required for repetition. Compare to the constants in
Strip/Widths.lean. Try a missing reason clause, circular justification,
wrong interface, omitted pin, invalid boundary and invalid seam. These
in-memory negatives must all fail the checks after digest verification.

The finite tests support mathematical lower bounds. The Lean theorems
about repeated blocks and the meaning of the local rules have separate
proofs. Decoding the archived data into those hypotheses still relies on
the Python implementation. Upper bounds are outside this test.
