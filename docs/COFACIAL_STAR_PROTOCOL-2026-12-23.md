# 真共面三点接口 / Cofacial triple controls · 2026-12-23

Two ordered drawings, all their prefixes and separately clamped controls.
Freeze the input/source manifest first. Reconstruct and verify all geometry,
then archive every unmodified producer result before exact checking. No
production solver modification or feedback. No sampling, seed, symmetry
quotient, relabeling or deduplication. The purpose is to test exact triple
reconstruction on two cofacial triples, not to estimate a failure rate.

## Drawings and predictions

Both use the standard 900 × 600 frame with the outer face p_r=1 and
inner frame face r=2 determined by the first frame dart. A triangle
means drawing its three directed sides in the listed cyclic order.

1. Star. Draw (80,60), (820,60), (450,560) enclosing x. From O=(450,255),
   draw three triangles enclosing a,b,c, each with O first. Their other
   vertices, in order, are ((355,160),(435,135)), ((510,155),(561,278)),
   ((451,389),(355,294)). Only the closing stroke of each triangle adds
   a face. The final simple dual edges are p_r–r, r–x, x–a, x–b, x–c.
   The real darts at O must witness the three leaves interleaved with
   three occurrences of x. All three leaf pairs are point-only.
2. Octahedron. Draw the 12 cube strokes in the [octahedron
   protocol](OCTAHEDRON_DRAWING_PROTOCOL-2026-12-23.md), without its
   five floating triangles. Then draw (580,190), (665,200), (642,297)
   enclosing a single leaf p_b of b. Its first vertex is F. Face splits
   occur at strokes 4, 8, 10, 11, 12 and 15. The ninth stroke is a bridge
   and adds no face. The final simple dual is the full octahedron on
   {r,h}, {a,c}, {b,d}, with p_r and p_b only. The five real sectors at F
   must give h,a,b,p_b,b up to cyclic order and reversal. The two contacts
   h–p_b and a–p_b are point-only, h–a is a real separator.

In both cases the terminals really occur around one primal vertex,
hence on a common facial walk in the dual even before suppressing
parallel edges. This does not require a simple boundary cycle.
Check integer segment crossings, real components, Euler and face counts
independently of Node. Node planarization, whole-line grouping, adapter
and geometry auditor are shared with the existing project.

## Procedure

- Run every drawing prefix starting from the frame alone, star 0–12 and
  octahedron 0–15. Use frozen off mode, zero initial decision/probe budget,
  one first step and at most 17 continuation events. At most six unanchored
  faces permit at most 18 strict unit decreases. Use no previous names.
- For each final diagram also run four controls fixing the first terminal
  separately to each color 1–4, then one control fixing all three terminals
  to 1,3,4 in order. Orders are (a,b,c) and (h,a,p_b). Total 39 fresh
  calls. The extra controls do not assert reachability. Save the entire
  base, trial and terminal evidence. Bind all scripts including the
  verifier in the plan, each adapted case and result in the archive,
  then seal the complete ordered index.
- Only after the seal, replay each path and check every initial, closed,
  trial, post-event and terminal matrix via independent raw-edge word
  enumeration and verified DFS. Include passive singles and require
  initialization, decisions and final witnesses to agree with the actual
  premise. Check the first loss of extendibility separately. The only
  expected UNSAT instances are the two triple clamps, each requiring
  both a raw negative certificate and a structural initial conflict.
- Independently enumerate raw final assignments in side order, then take
  exact pair projections on the terminals and form their natural join.
  For all 64 ordered triples compare this join to true support, to the
  stored first-terminal-conditioned remaining pair and to the test that
  the common neighbor (x or b) retains a single shared color supported by
  each of the three terminal values in the initial matrix. The latter
  test is restricted to the pairwise join. Keep a complete pair witness
  for every pair value and every spurious triple. Record the exact
  supports and complete words. The predicted join sizes are 64 and 36.
  The predicted excess consists precisely of the six permutations of
  1,3,4 in both drawings, as those exhaust the neighbor palette.
  Check the two filters on these inputs only.
- Maximum 8 faces, 4^6 raw assignments per premise, 1,000,000 DFS nodes
  per call. One process per stage, Node batch timeout 60 s, soft limit
  600 s per stage checked between cases. Missing evidence, timeout or
  resource exhaustion is incomplete, never success or negative proof.
  All artifacts are created exclusively. Use a fresh --stem to regenerate
  all stages, or a fresh --output file for a verification-only rerun.

~~~sh
python scripts/cofacial_star.py prepare
python scripts/cofacial_star.py produce
python scripts/cofacial_star.py check
~~~

## 口径

只在额外钉住接口时检验无解。点接触不添异色边，同色或异色关系不改变面身份。
两张图均独立从空框开画。完整轨迹的实际决策与离线施加的额外承诺分开统计。
三点同时出现于一条对偶面边界走法上，不要求该走法无重顶点。
