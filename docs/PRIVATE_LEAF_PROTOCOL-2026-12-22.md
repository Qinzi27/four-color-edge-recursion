# Private-leaf extension check · 2026-12-22

## Fixed question

For the labelled 32-vertex graph in
[`safe-commit-obstacle-path-protocol-2026-10-18.json`](../outputs/safe-commit-obstacle-path-protocol-2026-10-18.json)
(SHA-256 `313d24d05287774806d4af87cb3c286ad32e64675214a28dcf59bdd60c1542f8`),
test whether precisely the four constant assignments to **all sixteen private
leaves** fail to extend. There are no core pins. This is a static boundary
calculation on one known development graph. No claim of a new independent
family, geometric realization, reachable trajectory, or general completeness
is tested. The old solver and its original inputs stay frozen.

## Exact finite object and method

Use palette 1,2,3,4 with no permutation quotient or random seed. Within each
copy order the coordinates as u,v,a,b,y,c,d,z. Confirm both copies, four cross
edges and the perfect matching of private leaves against all original edges.
Enumerate all 4⁸ core words on one copy, keeping precisely proper words. For
each of the 4⁸ leaf words retain exactly the ordered pairs (u,v) realized by
some retained word disagreeing at every coordinate. Use bit sets of complete
core assignments. Group leaf words only by identical endpoint relation,
preserving multiplicity. Join every **ordered** pair of classes, checking all
four cross inequalities. A class pair is impossible exactly when it has no
compatible pair of endpoint assignments. Total weight must be 4¹⁶, with the
actual impossible words reported explicitly if the prediction passes.

The checker uses only the Python standard library and literal edges. It has
no calls to the production solver, the saved search oracle, or the proof's
triangle argument. An additional direct comparison on the four constant words
and all 8 × 4 × 3 one-coordinate variations checks the bit encoding.

## Resources and reporting

One worker, one graph, 65,536 core and 65,536 leaf words, at most 4,096
distinct endpoint relations, 16,777,216 ordered class tests, and a 180 s
soft limit checked between batches. Stop on drift, mismatch or resource
exhaustion. Incomplete work counts as unknown. Keep up to 16 incompatible
class examples, including a representative of any nonconstant failure.
Record the source and protocol hashes before enumeration. Use exclusive
creation for each new report. The default invocation prints the result and
does not write. Exhaustion or disagreement must return a failing exit code.

The October saved trajectory and the separate geometric scheduling lemma have
different evidence. Neither is inferred from boundary counts. No new choice
rule, propagation rule or production workflow is introduced here.
