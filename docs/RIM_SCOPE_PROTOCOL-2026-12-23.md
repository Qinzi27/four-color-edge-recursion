# Conditional parity on selected cycle vertices · 2026-12-23

**Static prediction and minimum-scope test.** This experiment checks the
separate script rim_projection.py. It does not run a geometric scheduler,
reclassify old runs, or provide an oracle to the frozen solver. All lists
are independent. Index 0 represents h. The n rim indices 1 through n
follow the cycle, each adjacent to both h and an unobserved apex r=t.
The two apices are nonadjacent. No additional edges, leaves, or arbitrary
pair restrictions enter. A feasibility flag is retained for empty scopes.

## Frozen profiles

Use labelled vertices, no color quotient, no random draws. The following
is the whole list. Retain repeats between families as controls.

- For n=3,…,8 use t=2 and all four colors everywhere. For each n also
  test h fixed to 2, and h forbidden 2, with the same rim.
- For n=4,6,8 use t=2, h in {1,2}. At every rim site independently
  use {3,4} or {1,3,4}. Test every bit pattern of these choices.
- For n=3,…,8 use t=4. Keep all four lists at h and restrict only the
  first rim vertex to {1}. Also test one empty rim list at position 1.
- For n=6 use t=1, h in {1,3,4}, and all 64 labelled rim profiles
  with either {2,4} or {2,3,4} independently at each site.

Total 18 + 336 + 12 + 64 = 430 profiles. For each test all subsets of
the n+1 sites including the empty set. Store canonical input hashes and
source hashes in a new plan, including this document. Never overwrite a
prior artifact. Use separate prepare, produce, check invocations. Each
production or offline verification stage has a soft 600 second cap,
checked between profiles. At most 4^9 literal raw assignments per n,t
in the verifier. At most nine observed sites and at most 336 candidate
extra scopes per arity cap (all subsets of sizes 3 through 5).
An incomplete run, timeout or memory exhaustion is unknown.

## Prediction and independent check

First produce all unary and pair supports by conditioning the apex and
propagating between endpoints on the two arcs. Predict missing tuples
and scopes for every subset and k=3,4,5 from the lists alone. Seal the
whole archive before any full-word enumeration. The q branch is active
if n is even, h allows t,q and all rim sites allow both colors outside
{t,q}. For h observed and at least two observed rim sites, remove a gap
between consecutive observed rim vertices exactly when it has an open
interior point allowing q. Two observed sites have *two* arcs. For b
remaining components predict 2^b−2 excess tuples per active color.
If several colors are active the cuts coincide. Require the proposed
ceil((b−1)/(k−2)) extra scopes to remove exactly the excess. With no
active branch, h absent, or fewer than two observed rim vertices,
predict no excess and no extra scope.

Then independently scan the literal four-color assignments using the
raw edges and lists. Project all true solutions. Compare every unary and
ordered pair bit. For each observed set form the exact pair join and
compare it with a direct projection. Check the program's selected
scopes on **every** pair-join row. For each gap, solve an independent
set-cover problem, without parity, gaps, connected components, or the
proposed bound. For each possible scope take the mask of spurious
tuples absent from the corresponding true projection. A valid constraint
cannot reject any tuple occurring in its own true projection. Thus the
minimum number of these masks covering the excess is the exact minimum
with direct conjunction, no auxiliary variables, and free exact binary
and unary projections. A dynamic program branches on every mask covering
the first uncovered row. For zero excess the empty family suffices.
No minimum over arbitrary encodings, clauses, running times or storage
bits is claimed. Keep aggregate counts, the first mismatch, selected
controls and a canonical per-profile stream hash. No sampling inference
or geometric reachability claim.

~~~sh
python scripts/verify_rim_scopes.py prepare
python scripts/verify_rim_scopes.py produce
python scripts/verify_rim_scopes.py check
~~~

To reproduce the three steps choose one new repository-local --stem
throughout. To recheck the saved archive specify a fresh --output during
check. The executable model is a separate certification tool.
