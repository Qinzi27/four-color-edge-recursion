# Early private leaf via a dangling edge · 2026-12-23

This second, targeted development experiment follows the [double-frame
run](PRIVATE_LEAF_FRAME_PROTOCOL-2026-12-23.md). It tests how geometry can
change the first choice without changing the simple dual. It was designed
after observing a1 first in the 71-stroke baseline. It is not held out.

Use the same input generator. In the triangle for p_a1, and only there,
replace the three strokes (zero-based 35,36,37) by the directed cycle
(450,60) → (390,82) → (390,92) → (450,60). For case A stop there. For case
B append the stroke (450,60) → (420,73). Both maps share their first 71
strokes. Verify all 73 geometry prefixes including the empty frame via the
same coordinate, Euler, rotation, contact and source checks. The only new
edge in B should be a real same-face bridge. Check the complete labelled
simple graph on both maps. Preserve the oriented exterior and inner frame
anchors 1,2. Prediction A selects a1 first, B selects p_a1 first while its
core neighbor is undecided, and neither loses a solution set entirely.

Freeze source hashes, inputs and budgets before geometry, then save both
full adapted inputs before the two coloring runs. One worker per case
(parallel allowed), unchanged solve_ablation off, 89 chain events plus
the separate first step, no pair probes or randomness. No transfer of
states between maps. Run on the two final maps, not the 71 shorter
prefixes. Save and re-read both producer records and their index before
any new exact query. Offline use the frame checker's full-word projections
and raw-edge DFS with verified certificates on the initial, closed, trial
and post-event states, separating initial pins, commits, passive singleton
domains and rejected trials. Report the first loss and preserve its
predecessor witness and complete successor evidence. Audit every saved
event using the frozen structural checker. Separately extend the original
on-arm checks to all 32 hypothetical initial pairs, including their exact
supports. These are not actual commitments.

Limits per worker are 1,800 soft seconds checked between stages or cases,
60 seconds for the Node batch, 1,000,000 nodes per DFS premise. Bind the
offline checker before offline computation. Use Python standard library
and the existing Node geometry exporter. Timeout or missing proof is
unknown, never a pass. Preserve all issued artifacts with exclusive
writes. No retuning after a failure. The bridge may change scheduling
only, and never supplies an inequality or creates a face.
