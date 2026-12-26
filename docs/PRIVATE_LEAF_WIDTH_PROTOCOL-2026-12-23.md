# Havel core subsets and one common face · 2026-12-23

## Question and fixed input

The [October raw graph](../outputs/safe-commit-obstacle-path-protocol-2026-10-18.json)
has SHA-256 `313d24d05287774806d4af87cb3c286ad32e64675214a28dcf59bdd60c1542f8`.
Check all 32 labels, all 42 distinct separators, the empty anchors and the
decomposition into two eight-vertex copies, four cross edges and 16 private
leaf edges. Remove the leaves for this check. Keep the original core labels.
Bit 0 through bit 15 correspond respectively to
`u1 v1 a1 b1 y1 c1 d1 z1 u2 v2 a2 b2 y2 c2 d2 z2`.

For each integer mask from 0 through 65,535 inclusive, take the vertex-induced
subgraph J of the 16-vertex core. Let B consist of the selected vertices other
than u1, v1, u2, v2. Test whether each mask admits one of the two certificates
below. This implies that if all B vertices lie on one face of some plane
embedding of J, then J has treewidth at most two. No colors, histories,
geometric inputs, random sampling, symmetry reduction or solver calls occur.
These are all labelled subsets of one development graph. They are not claimed
to be reachable algorithm states.

## Certificate search and verification

1. Repeatedly eliminate the first remaining vertex of degree at most two,
   joining its two remaining neighbors whenever it has two. Verify a full
   elimination order independently by starting with the original induced
   edge set, recomputing live neighbors and adding each required fill edge.
   A successful order proves the width bound. It says nothing about whether
   B can be placed on one face.
2. If elimination stalls, look for a previously certified subdivision on a
   subset of this mask. Every proper subset occurs earlier in numeric order.
   Otherwise, try deleting edges in lexicographic order, retaining a deletion
   if elimination still stalls. Trace the remaining paths from the four
   degree-three vertices. The stalled search itself proves nothing.
3. Verify against the original graph that six nonempty simple paths join
   exactly the six pairs of distinct branches, have disjoint interiors and
   contain no branch internally. For each of the four triples of branches,
   require a vertex of B on the subdivision absent from that triple's cycle.
   In a plane K4 the four faces are precisely its four triangles, and
   subdivision only lengthens their boundaries. Erasing other vertices and
   edges cannot separate vertices incident to one face. Thus this certificate
   rules out a common face for B. Reuse requires containment of the verified
   vertex mask, sufficient because every J is induced from the same graph.

## Resources, failures and replay

One standard-library Python worker, at most 65,536 masks, at most 26 edge
deletion attempts per new template, and a 180-second soft limit checked
between masks. Bind input, script and protocol bytes before enumeration.
Record completed counts by size, templates with multiplicities and a largest
successful order example. Hash the entire outcome stream as ASCII compact
JSON arrays, each terminated by LF. Rows are `[mask,"order",index_list]` or
`[mask,"subdivision",template_mask]`, in numeric mask order. Indices are
zero-based. The templates themselves are printed with vertex names.

Stop at the first unmet obligation. Time or memory exhaustion and absence of
a usable certificate mean unknown. A failed verification or input mismatch
is an error. Record the mask when applicable and exit unsuccessfully.
No partial run counts as a pass. Recreate the complete result on stdout
with `python scripts/verify_private_leaf_width.py`. The optional
`--output outputs/private-leaf-width-2026-12-23.json` uses exclusive creation.
Use a fresh name for any new output.
