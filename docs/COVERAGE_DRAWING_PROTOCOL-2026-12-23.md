# 真实二点口袋与三点截角 · 2026-12-23

**Purpose.** Two new, ordered drawings for structural coverage analysis.
These are fixed examples, with every construction prefix retained. They are
not a sample of arbitrary plane graphs, nor a test of the universal coverage
of a particular decomposition. Predict the exact simple region graph, keep
the frozen policy and independently check its entire decision history.

## Ordered inputs

Use the standard 900 by 600 frame. Orient the two frame sides as before
with the exterior p_r fixed to 1 and the interior r to 2. Recompute the
anchors from the original frame dart for every prefix. Following the
[earlier cube geometry](OCTAHEDRON_DRAWING_PROTOCOL-2026-12-23.md), put
A=(160,70), B=(740,70), C=(740,530), D=(160,530), E=(320,190),
F=(580,190), G=(580,410), H=(320,410). A cycle includes its closing edge.
Each segment is one directed stroke.

1. Pockets, lengths 0–16. Draw ABCD, EFGH, AE, BF, CG, DH. Add
   (400,190)→(450,150)→(500,190) on the a side of EF and
   (580,250)→(630,300)→(580,350) on the b side of FG. Subdivide EF
   and FG at the four T-junctions as their endpoints appear. Splits
   occur at strokes 4,8,10,11,12,14,16. Stroke 9 is a primal bridge.
   Strokes 13 and 15 end in a dangling tip and create no new face.
   Final real V=4+8+6=18, E=4+12+4+4=24, C=2, F=24−18+2+1=9.
2. Truncation, lengths 0–15. Replace F by three points, one on each
   ray. Take P=(540,190) on FE, R=(580,230) on FG, Q=(620,160)
   on FB. Draw ABCD, EPRGH, then PQ, QR, AE, BQ, CG, DH.
   P,Q,R enclose the new triangular face. No old F or interior radii
   are drawn. Splits occur at strokes 4,9,11,13,14,15. Stroke 12
   is a primal bridge. Stroke 10 ends in a dangling tip.
   Final real V=4+4+6=14, E=4+4+5+2+4=19, C=2, F=19−14+2+1=8.

In each drawing the six core regions form the complete tripartite
graph with parts {r,h},{a,c},{b,d}, giving 12 true adjacencies. Include
the frame pair p_r,r. The pockets x and y have exactly the neighbors
{a,h} and {b,h} respectively, giving 12+1+4=17 true pairs. The
truncation x has exactly {a,b,h}, giving 12+1+3=16 true pairs. In both
drawings, a,b,h are a true triangle. An exterior consisting of that
triangle and the two pockets admits bags {a,b,h},{a,h,x},{b,h,y}.
The triangle with the truncating vertex x induces a K4, which cannot
be put in a width-two decomposition with that chosen interface.
This tests one split only. It is not a rejection of every partition.
Each anchored core has 24 colorings, since h=2 allows 18 three-color
rim words and each of the other three h colors allows two alternating
rim words. Each pocket avoids two different colors and has two choices.
The truncation avoids three different colors and has one choice.
Predict 24·2·2=96 and 24·1=24 full solutions, respectively.

## Evidence and limits

- Freeze this script, protocol, inherited source hashes, geometry inputs,
  every ordered prefix and resource limits. No seed, quotient by symmetry,
  filtering of repeated topologies, control pins, old colors or sampling.
- Check real segment contacts by integer arithmetic and count vertices,
  edges and components independently. Verify Euler and the predicted
  split positions, same-face bridge/dangling edges, final labelled
  adjacencies, and simple face correspondence. Original graph counts
  exclude the adapter's virtual connections. Only real separators
  contribute inequalities. Node planarization and whole-line metadata
  are shared with the existing geometric adapter.
- Produce all 33 off-mode runs with fresh starts via the frozen ablation
  implementation. Zero initial choice and probe budgets, one first step,
  at most 20 subsequent events, for at most 7 non-anchor variables
  and 3·7 strict unit decreases. Store and read back all adapted inputs
  before producing, then store and bind every ordered run before checking.
- Reconstruct geometry and validate the full archive barrier before any
  exact query. Use the [existing offline verifier](../scripts/check_octahedron_trajectory.py)
  to replay all certificates and compare initial, closed, trial, post-step
  and terminal matrices to all true unary and binary supports. Enumerate
  clamped raw words in face order, at most 4^7 candidates per map. A
  second independent DFS permits up to one million nodes per premise.
  Record a first loss, all decisions and passive singletons, post-parent
  status, final assignment and cost. A surplus relation is a diagnostic,
  not evidence of a wrong commitment. No oracle feedback or rescue.
- Per stage use a 600-second soft limit between runs, 60 seconds per
  Node batch. Unknown, resource exhaustion, and missing checks are not
  successes. All files are created exclusively. Use the same new --stem
  for a fresh full replay, or check --output with an unused report path.

~~~sh
python scripts/coverage_drawing.py prepare
python scripts/coverage_drawing.py produce
python scripts/coverage_drawing.py check
~~~
