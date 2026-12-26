# Bipyramids with two private leaves · 2026-12-23

## 静态问题 / Static question

How far do plain path consistency (PC) and the existing structural closure
recover exact unary and binary projections? These are 18 labelled abstract
precolorings on six small bipyramids with just two private leaves. There is
no geometry, no schedule, no commitment, and no reachability claim. In
particular a prescribed p_h=2 is not a recorded algorithm event. These
controls do not establish general completeness or a new four-color proof.

## Inputs, controls and predictions

In order n=3,…,8 take distinct vertices r,h,v0,…,v(n−1),p_r,p_h. Join
successive rim vertices cyclically, then each apex r and h to every rim
vertex. Include only the two further edges r–p_r and h–p_h. There are n+4
vertices and 3n+2 distinct undirected edges. Every edge is a separator in
the input language. The apices are not adjacent. Fix r=2 and p_r=1. For
each n, leave p_h free, then pin it to 1, then to 2. Do not remove a free
leaf. No sampling, adaptive choice, randomness, color or graph quotient.

- When h=2, the rim has three available colors, hence T = 2^n + 2(−1)^n
  colorings. When h differs from 2 it has two, hence D = 1 + (−1)^n.
  Indeed, with q colors, an unrestricted proper path of n vertices has
  q(q−1)^(n−1) choices. Its ends agree precisely when the first n−1
  vertices close to a proper cycle (treat a two-vertex cycle as a single
  inequality). Thus C_n = q(q−1)^(n−1) − C_(n−1). Starting at
  C_2 = q(q−1), substitution gives C_n = (q−1)^n + (q−1)(−1)^n.
  Predicted totals in leaf order are 3(T+3D), T+2D, 3D respectively.
- Odd n forces r=h, so p_h=2 makes the anchors impossible. Plain PC is
  expected to retain unsupported values on the other two odd controls and
  to miss the conflict on the third. The structural run can use the
  existing odd-cycle common-neighbor equality.
- Even n with free p_h or p_h=1 serves as an expected exact PC control.
  For p_h=2 and n=2m, rim and h all exclude 2. Every remaining plain-PC
  pair has a third support because two endpoints forbid at most two of
  three colors. However, a true coloring alternates two rim colors.
  The same parity needs equality, eliminating six of nine values on each
  of 2×m(m−1)/2 pairs. Opposite parity needs inequality, eliminating three
  values on each of m²−2m nonedges. Thus expect 12, 45, 96 extra pair
  values for n=4,6,8. The existing conditional diamond can propagate
  equality between rim vertices two apart using the common edge joining
  h to the intervening vertex.
- These predictions are tested separately from preservation. Failure of a
  prediction must remain visible. Conflict certificates are evidence of
  empty solution sets under those anchors only.

## Evidence and limits

1. Before production freeze all 18 raw inputs, their canonical SHA-256
   digests and file hashes for this script, protocol, and the October
   ablation manifest (SHA-256
   1851aeed6227dd35462e61b6dd354dff902def39e1c47526c546cdfb8c2d509d)
   and verify all 357 inherited sources. Retain any additional repository
   modules loaded by the program. Use exclusive creation and a fresh stem
   per attempt.
2. In a producer-only invocation, build the complete literal matrix on
   the raw domains and edges, including diagonal identities and all
   unconstrained nonedges. Run unmodified relation_closure. Separately
   call solve_triangle_saturation on each same raw document with both
   decision_limit and probe_limit zero. The top-level budget status may
   therefore be incomplete. The sole main phase is the observation.
   Persist all original matrices, traces and full envelopes, read them
   back and seal the batch by hash before starting any exact check.
3. In a separate verification invocation, independently reconstruct the
   plan and verify saved evidence. Use audit_matrix_closure and
   audit_triangle_saturation to check inferred relations and certificates,
   including full raw assignments in the latter and an independently
   verified raw DFS result. Separately enumerate each of the 4^n labelled
   rim words and every allowed h and p_h combination on the raw edges,
   retaining all assignments compatible with the anchors. No producer
   masks, inferred relations or symmetry are used in this enumeration.
   Keep a witness when nonempty, full projection masks, the solution
   stream digest, and the independent DFS evidence including UNSAT trees.
4. Report true supports lost and unsupported values retained separately
   for unary literals and pairs of distinct vertices i<j (all ordered
   color pairs). Check transpose symmetry. If a closure stops early on
   conflict, count its residual literal entries separately from its logical
   empty relation. Never use a missed conflict as evidence of SAT. Reveal
   every discrepancy, including the first example in each category.
5. One process per stage. Soft limit 300 seconds per invocation checked
   between cases. The largest enumeration checks 4^8 rim words and at
   most 4^10=1,048,576 raw assignments, also the standard audit's raw
   product cap. Independent DFS cap 1,000,000 nodes per case. Resource
   exhaustion or incomplete work is unknown. No online oracle feedback.
   Predicted overapproximations are control outcomes, not successful
   recovery of support. Failed checks do not authorize retries with
   modified controls.

## Replay

Run these commands from the repository root. Existing files are never
overwritten. To replay just the third stage against the preserved producer,
supply a fresh --output. Use --prefix with the same new repository-local
stem in all three commands to reproduce production.

```sh
python scripts/verify_bipyramid_controls.py prepare
python scripts/verify_bipyramid_controls.py produce
python scripts/verify_bipyramid_controls.py check
```
