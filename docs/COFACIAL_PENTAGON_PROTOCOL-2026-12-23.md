# Simple facial pentagon / 对偶五边形接口 · 2026-12-23

Static geometry and exact projection check only. This targeted extension
of the [cofacial examples](COFACIAL_STAR_PROTOCOL-2026-12-23.md) does not
test any production policy, priority rule, or reachable decision history.

Use the same octahedron with one triangular b-leaf, ending at stroke 15.
Write B=(740,70), F=(580,190), G=(580,410), U=(665,200), V=(642,297).
The leaf has vertices F,U,V. Add the stroke P→U where P=(660,130)
is the midpoint of BF. Add V→Q where Q=(580,300) is the midpoint of FG.
These two real T-junctions subdivide BF and FG respectively. Independent
integer crossing and Euler checks on the resulting segments cover all
18 geometry prefixes from frame to stroke 17. Compare the geometry-only
Node export, shared adapter and geometry auditor at each prefix.

The new faces y,z replace the repeated b sectors at F. Verify the actual
real dart order h,z,p_b,y,a up to cyclic shift or reversal, all distinct.
Check every simple dual edge. The only added edges relative to the old
graph are the three incident to y with neighbors a,b,p_b and the three
incident to z with neighbors h,b,p_b. Only true separators imply
inequality. The two non-edge terminal pairs touching at F stay nonedges.

Pin the frame p_r=1, r=2. Freeze ordered inputs, hashes, limits and logic
before computation, save and read back all geometry before exact enumeration.
Exhaust all 4^8 labelled assignments of the eight free faces, without
symmetry reductions or seeds, in raw side order. Retain all proper words
and projections to (h,a,p_b), with a full witness per pair value. Compare
the support on the original eight faces to the earlier archived words only
after the new enumeration. Each original word has independently nonempty
lists for y,z. Among three choices of p_b for each of 24 core assignments,
p_b=a and p_b=h each give two lifts, and the other choice gives one lift.
Thus expect 24 × (2+2+1)=120 words. Expect the same join of size 36,
exact support of size 30, and six forbidden permutations of 1,3,4.
Verify the exact joint relation also by the single shared b-support test
on the joined rows. No claim of a universal ternary test.

One process per stage. Node timeout 60 s, stage soft limit 180 s, with
resource exhaustion or missing checks recorded as incomplete. Files are
exclusively created. Use --stem with a fresh output stem to repeat.

~~~sh
python scripts/verify_cofacial_pentagon.py prepare
python scripts/verify_cofacial_pentagon.py geometry
python scripts/verify_cofacial_pentagon.py check
~~~
