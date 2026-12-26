# Independent finite checks for the Ore composition note

Frozen scope · 23 December 2026. This is a static finite verification of
two relations and of the bad-cover criterion. No online coloring policy,
geometric scheduler, random input family or saved coloring is an input.

* The code uses the literal edge constraints of a correspondence cover.
  P tests every edge deletion for a supported perfect matching.
  Q tests every unordered nonempty bipartition of every neighborhood for
  a matching of unsupported terminal pairs. R tests whether lack of a
  coloring is equivalent to being canonical. Labels are zero-based.
* Enumerate full covers on C3, C5, K4, the wheel on a 5-cycle and the
  7-vertex composition M of two K4s. Include each derived graph for P
  and Q separately. Normalize the lexicographic Kruskal spanning tree
  to identity. Enumerate all permutations on all remaining edges independently.
  There is no quotient by simultaneous conjugation or graph automorphisms.
  Rooted tree relabeling is a bijection on assignments and preserves the
  relevant relations up to separate row and column permutations.
  No claim that the enumeration contains every partial cover.
* A second solver takes the literal graph and an arbitrary matching on each
  edge. It checks all non-tree-normalized sampled instances by depth-first
  search with fixed terminals. On each of M composed with M, the Havel core,
  K5, the cone over M and K5 composed with K5, take 24 independent draws
  per property in the order R,P,Q. Use CPython's random.Random(2718281828)
  without resetting. Alternate random full covers and deletion of each
  matching entry with probability 1/4. For each P or Q case draw the
  distinguished edge or unordered split uniformly with replacement.
  Also run an ordinary cover and a single-pair deletion on each original
  graph. These are diagnostic examples, not a probability estimate.
* Compare the M full-cover R histogram to an independently written DFS
  using all 6^5 normalized covers. No colors or decisions are shared.
* Include the exact labelled vertex and edge lists, seed, source and plan
  hashes, result counts and digests of the ordered cases. Require canonical
  status by direct propagation of bijections along graph edges in the
  sampled cases. No inference uses the Ore decomposition during search.
* One process per implementation. Soft deadline 300 s for the main census,
  60 s for the second M enumeration. Fail closed on a discrepancy or resource
  exhaustion. A result is complete only when every loop terminates. Output
  files are created exclusively. Running without --out writes to stdout.
  Invalid or incomplete attempts never supply missing cases to a later run.

## Quantitative supplement specified before the main census

In addition to support, test the integer capacities for P by every
bipartite cut, and for Q by all row and column shortfall sums. For R
test at least T solutions if some matching is partial, and at least 2T
for full noncanonical covers of Ore graphs. Use T=((q-1)!)^h there.
The wheel and cone examples outside the Ore class are controls for
support only (T=1, no factor of two required). The sampled graphs are
constructed deterministically in the order above, edges sorted before
drawing matchings. Record the exact graph lists with each report.
Signed permutations use -1 for a missing matching entry. All random
choices are local to the sample. The independent M script writes its
receipt in a user-selected new location or to standard output.
