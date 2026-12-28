# Repeating families · verification scope · 2026-12-28

Use the two hash-pinned archives in PLAN.md. This pass targets all six
families of Widths.Inputs in their original orientations. Cover all 20
local tasks (three per family and two extra return implications for
three18), 39 release cases, 1,334 complete colourings and 1,122 seams.
No search, randomness or sampling. Check the width, palette, length,
weight and every column of every possible released row.

For the six comb or staircase and loop witnesses, use a complete row as
the cut state. A nonempty left run has a loop immediately before the
released block. A nonempty right run may need one transition block
before the loop. Check length zero separately for an internal release.
To remove the last lower-bound assumptions, build Verified.Repeats
from the actual words, local deductions and these release checks.

Python 3.10+ converts data into ordinary Lean declarations. Limit the
translation to 120 CPU seconds per generator and 16 MiB per output.
Require a byte-for-byte comparison on replay. Lean 4.22.0 must rebuild
each module within 600 seconds. An unsuccessful check is inconclusive.
The standard axiom and warning checks still apply. No upper scan or
prefix enumeration is certified by a lower-bound witness. A separate
local pruning lemma will be checked against the grid definition.
