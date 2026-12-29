# Minimal precolouring conflicts on framed grids

**Lean 4.22.0 · fixed-width growth · explicit witnesses at widths 15 and 18**

A rectangular grid is surrounded by one frame of colour 2. At most $j$ colours may appear on prescribed cells. A completion may use all four colours. A conflict has no completion, but every single-pin deletion has a completion. We maximise the number of prescribed cells in such a conflict. The frame contributes nothing to this number.

## Width 18 · least period proved in Lean / 十八列最小最终周期已证

[Proof and calculations · 中英对照](formal/period/README.md) · [Theorem statements](formal/period/Strip/Verified18.lean) · [Kernel audit](outputs/odd-formal-period18-2026-12-29-r1.json) · [Build history for this branch](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/period18-lean.yml?query=branch%3Aformal%2Flean422-coverage18-20261229)

For odd heights, put $\Delta(m)=H_3(m,18)-H_2(m,18)$ and $R(m)=3\Delta(m)-2m$.

* $H_3(m,18)=12m-10$ for **every odd $m\ge23$**. All 38 original upper-bound tests are proved. No geometry assumption or external coverage table is required.
* For odd $m\ge67$, $H_2(m+6,18)=H_2(m,18)+68$ and $\Delta(m+6)=\Delta(m)+4$.
* The positive even periods of $R$ on an eventual tail are exactly the positive multiples of **six rows**. The earliest odd start $B$ lies in $[17,67]$.
* **Open in Lean** — the equality $B=25$. [The exact criterion](formal/period/Strip/Final18.lean) requires ten equalities of two-colour increments and one failure at 23. The stronger exact two-colour formula has a separate [73-count test](formal/period/Strip/SeventyThree.lean).

The five end exclusions, the compressed pair of ends and the five-row two-colour proof all reconstruct kernel proof terms. [Separate whole-board experiments](formal/period/whole/README.md) provide an independent computational check. The earlier results below describe intermediate stages of the proof.

[Proof from the grid definition](docs/FORMAL-2026-12-28.md) · [Witnesses and upper-bound hypotheses](docs/WIDE_CERTIFICATES-2026-12-28.md) · [Offline proof explorer](docs/WideProof.html) · [Build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-framed-strip-20261228)

[Boundary proof and rate reduction](docs/BOUNDARY-2026-12-28.md) · [Six families and three-colour rates verified at fc40740](https://github.com/Qinzi27/four-color-edge-recursion/actions/runs/52279297939) · [Report for that commit](outputs/odd-formal-kernel-2026-12-28-r6.json)

The linked report covers 40 modules, 160 declaration checks and 45 digests. For the larger-budget generalization and the gap criteria below, use the run matching the exact checkout in the build history. The reports refer to immutable commits.

## Odd-height bound at every width

[Settlement.uniform](formal/Strip/Settlement.lean) proves that for **every** width $n\ge4$ and every odd height $m\ge5$,
$$
3H_2(m,n)\le 2(n-1)m+6.
$$
At width 15 this gives $3H_2(m,15)\le28m+6$. The width-specific proof below reduces $28$ to $27$.

A row with a single tree cell at one of its two ends needs special care. [SideCount](formal/Strip/SideCount.lean) uses a three-column step at widths zero and one modulo three. For the other widths, [ReachSide](formal/Strip/ReachSide.lean) uses a cut in the critical tree to force two successive vertical edges on the same side. [Single](formal/Strip/Single.lean) then forces a turn either towards a known pin or away from the occupied side. [Outward](formal/Strip/Outward.lean) excludes both directions.

## Width 15 on odd heights

For odd $m\ge7$, [Fifteen.ceiling](formal/Strip/Fifteen.lean) proves $H_2(m,15)\le9m+2$ directly from the grid definition. Write $p$ for the number of pins and $C$ for the cost of a critical layout. The two end pairs retain at least four units each and the other $m-4$ rows retain at least three each. Hence

$$
C\ge4+3(m-4)+4=3m-4,\qquad 3p=30m+2-C\le27m+6.
$$

[PairEnd](formal/Strip/PairEnd.lean) handles the ends. [Interior](formal/Strip/Interior.lean) takes a crossing row with fewer than three units and produces a neighbour that can spare one. [Donors](formal/Strip/Donors.lean) and [Transfers](formal/Strip/Transfers.lean) handle simultaneous requests, including a shared donor. Rows outside the tree span have a separate accounting argument.

The middle-row step uses [a five-row lemma](formal/Strip/Sieve.lean) specific to width fifteen. [Window](formal/Strip/Window.lean) and [LowCost](formal/Strip/LowCost.lean) prove the necessary hypotheses from the board, including the odd-height restriction. [PropTrace](formal/Strip/PropTrace.lean) asks the bundled CaDiCaL for unit propagation hints and reconstructs ordinary Lean proof terms. The kernel checks the result without any assumption about the solver or an external enumeration.

Combining the ceiling with the certified lower families gives
$$
-7\le H_2(m,15)-9m\le2,\quad -8\le H_3(m,15)-10m\le-1,\quad
-10\le \Delta_{15}(m)-m\le6.
$$
Here $\Delta_{15}=H_3-H_2$ at width fifteen. All three errors are eventually periodic on odd heights. The slopes are $9,10,1$. This proof does not determine the exact first height or least period.

## Width 18 on odd heights

[The theorem statements](formal/Strip/Eighteen.lean) start from the grid optima. Write $\Delta(m)=H_3(m,18)-H_2(m,18)$. For odd $m\ge7$ the conclusions are

$$
3H_2(m,18)\le34m+6,\qquad -36\le3\Delta(m)-2m\le53.
$$

* For $m=3q$ in this range, $H_2(m,18)=34q+2$. For example, $H_2(9,18)=104$.
* Both $3H_2(m,18)-34m$ and $3\Delta(m)-2m$ have periodic tails on odd heights.
* For some positive integer $k$, every sufficiently large odd $m$ satisfies $\Delta(m+6k)=\Delta(m)+4k$. This establishes the slope $2/3$. The proof at the top of this page now gives k = 1 and a bound for the first height.

For the earlier proof use the run at its exact commit in [build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-framed-strip-20261228). The verification script checks each public declaration's transitive axiom dependencies.

### Earlier width 18 reduction to twenty counts

[Proof with calculations · 中英对照](formal/shapes/MIDDLE.md) · [Updated Lean audit](outputs/odd-formal-shapes-2026-12-29-r2.json) · [Index checks](formal/witness/middle.py)

[LongStrip.step and stable](formal/shapes/Strip/LongStrip.lean) prove that the three-colour excess is nondecreasing on odd heights from 49 and constant from 81. Both thresholds are sufficient. This argument alone does not identify the constant. [TwentyChecks.original](formal/shapes/Strip/TwentyChecks.lean) proves that the original 38 tests are equivalent to twenty single-count exclusions at fourteen of the original heights.

| Counts to exclude | Heights |
|---|---|
| $12m-8$ | 23, 25, 27, 29, 31, 81 |
| $12m-9$ | Odd heights 23 through 47, and 81 |

[Nineteen.profile](formal/shapes/Strip/Nineteen.lean) allows omission of $(23,267)$ when only the gap profile is required. At this stage nineteen three-colour exclusions and the two-colour upper bounds remained open. The separate [colour proof](formal/shapes/COLOUR.md) checks 2,079 concrete prefix exclusions on real critical boards. The new proof discharges both rows of the table.

#### Earlier reductions and limits of the external search

[Proof and audit boundaries · 中英对照](formal/PLATEAU18.md) · [Theorems](formal/Strip/Plateau.lean) · [Executable reference test](formal/Strip/BoardCheck.lean)

For odd $m\ge23$, $E(m)=H_3(m,18)+10-12m$ lies in $[0,6]$. From odd height 77 onward it is nondecreasing. The proof constructs a genuine minimal board with two extra rows and 24 extra pins whenever $E(m)>0$. The first maximum is attained by $M=14\cdot5^{18}\cdot2187^{12}\cdot3^{729}+541$. Thus $H_3(m+2,18)=H_3(m,18)+24$ at every odd height $m\ge M$.

The [separate contraction proof](formal/CONTRACTION18.md) shortens a violating board by two rows and exactly 24 pins. [FinalAnchor.stable](formal/extra/Strip/FinalAnchor.lean) proves **$H_3(m+2,18)=H_3(m,18)+24$ at every odd $m\ge121$**. This is a sufficient starting height. The new proof identifies the constant.

[The corner and seam proof](formal/CORNER18.md) proves $H_j(m,18)\le12m-8$ for **all** $m\ge23$ and $j>0$. Together with the lower family this gives $0\le E(m)\le2$ on odd heights from 23. [FortyThree.top38](formal/ends/Strip/FortyThree.lean) excludes $12m-7$ through $12m-4$ for every original height. That covers 152 of the 228 height/count pairs. This left two counts per height.

The [earlier reductions](formal/ANCHOR_TESTS18.md) use insertion and contraction on actual minimal conflicts. They do not assume a geometry model. Combining them with the corner bound leaves **43 pairs at 24 heights**. Check both $12m-9$ and $12m-8$ at odd heights 23 through 57 and at 121, and only $12m-9$ at odd heights 59 through 67. [FortyThree.compact](formal/ends/Strip/FortyThree.lean) proves that the conjunction is equivalent to the three-colour formula for every odd $m\ge23$. The new proof establishes the conjunction.

[PackOptimal](formal/witness/PackOptimal.lean) reduces the two-colour task to 117 pairs at 15 heights under two hypotheses in [TwoSmall](formal/witness/TwoSmall.lean). These require reclosure at full tree rows and a bound for disjoint windows in their absence. Both hypotheses are now proved. The new test list has ten heights. [A direct gap test](formal/TRACK18.md) proves unconditionally that on any tail beginning at or after 121 the gap residual has exactly the same even periods as the two-colour residual. This includes the six-row recurrence on heights $3$ modulo $6$.

[EndShapeTests.compact](formal/shapes/Strip/EndShapeTests.lean) splits the 43 pairs into 24 counts at charge 29 and 19 at charge 26. The latter require one of [two types of end pattern](formal/shapes/README.md). An exhaustive external search rejects both. The geometry search is external. The [new build](formal/shapes/search/check_palette.py) reconstructs the colour refutations and checks their meaning on the original grid. The [Lean report](outputs/odd-formal-shapes-2026-12-29-r1.json) and the [external report](outputs/odd-e2-shapes-2026-12-29-r1.json) have different scopes.

The main CI job checks the reduction through height 127 and the separate large-$M$ route. A second job builds the contraction, corner, end-pattern and middle-interval proofs, including the gap transfer from 81, then runs the finite search separately.

### Exact onset and gap tests at width 18

Write $d_j=H_j-L_j$ for the signed difference between the maximum and the certified lower witness of budget $j$, and $D=d_3-d_2$. [Offsets](formal/Strip/Offsets.lean) proves the exact decomposition and a periodic tail for $D$. The proposed formula holds at a given odd height if and only if the two deficits agree there. [Endpoint.offsets](formal/Strip/Endpoint.lean) shows that the least positive even period is 6 with earliest odd start 25 if and only if both of the following hold.

* $D$ is separately constant on the three progressions starting at 25, 27 and 29 with step six.
* $D(23)\ne D(29)+2$.

[TailCut.periods](formal/Strip/TailCut.lean) proves a **conditional** result. Its inputs are a two-colour potential on 34 layers, two three-colour map returns with rejected terminal tests, and coverage of hypothetical counterexamples by both scans. The concrete maps, the checks of their entries and the coverage proofs are external to this branch.

Under those hypotheses, for odd $m\ge25$ with $m=3q+r$ and $0\le r<3$, one has
$$
H_2(m,18)=34q+2+2[r=2],\qquad H_3(m,18)=12m-10.
$$
Thus $R(m)=3\Delta(m)-2m$ takes values $-2,-36,26$ for residues $1,3,5$ modulo six. Any positive even period $t$ must satisfy $3\mid 2t$, hence $6\mid t$. The three-colour conclusion already holds at 23 under the same hypotheses. The certified lower bound $H_2(23,18)\ge244$ gives $R(23)\le3(266-244)-46=20$. For every positive multiple $t$ of six, $R(23+t)=26$. This excludes every odd starting height below 25 even for larger periods. Heights are measured in rows.

### Finite bounds for counterexamples

[The new proof and its limitations](formal/FINITE18.md) start with the original grid. Put $M=5^{18}3^{813}$. In each odd residue class modulo six, the largest value of $3H_2-34m$ from height 25 occurs at some $m<126M+582$. For $H_3-12m$ from 23 the bound is $m<42M+186$. [Peak.peak](formal/Strip/Peak.lean) proves both results unconditionally.

[FiniteTail](formal/Strip/FiniteTail.lean) proves the two optimum formulas above equivalent to bounded checks on actual maxima and also to existence of local potentials for an [exact two-sided row relation](formal/Strip/LocalPath.lean). This removes the need to assume the coverage of an unspecified scan in the new route. The cutoffs have 403 digits. The finite checks remain open in Lean, as does construction of the two tables. [A separate example](formal/witness/SeamFailure.lean) shows why the compressed cut must handle releases in the seam itself.

### A criterion for the gap itself

[Protected segments and the gap test](formal/GAP_TEST18.md) give an explicit period and a bound on when it works. The argument keeps one zero-score segment while shortening the rest of a board. [GapTest.iff_periods](formal/Strip/GapTest.lean) proves that a finite test on the difference alone is necessary and sufficient for least positive even period 6 and earliest odd start 25. Its evaluation is still open in Lean. The finite description allows the two individual errors to cancel.

### Proof route

1. [Core](formal/Strip/Core.lean), [Tight](formal/Strip/Tight.lean), [Connected](formal/Strip/Connected.lean) and [Acyclic](formal/Strip/Acyclic.lean) extract a critical tree from a minimal conflict with more than two pins. [Incidence](formal/Strip/Incidence.lean) proves $C=2mn+2-3p$ and $3H_j+2\le2mn$ when both dimensions are at least four.
2. [Chart](formal/Strip/Chart.lean) reads colours from single-hole witnesses. [Shift](formal/Strip/Shift.lean) rules out a pair that would repeat two columns farther along a finite row. [Rigidity](formal/Strip/Rigidity.lean) propagates a straight column to both ends. [Spine](formal/Strip/Spine.lean) shows this forces even height.
3. [Angles](formal/Strip/Angles.lean) splits repeated contacts into turns and unused contacts. [Allocation](formal/Strip/Allocation.lean) assigns them to row groups. [Segments](formal/Strip/Segments.lean), [Ends](formal/Strip/Ends.lean), [SideCount](formal/Strip/SideCount.lean) and [DryPay](formal/Strip/DryPay.lean) supply two distinct charges per group.
4. [Total](formal/Strip/Total.lean) counts these disjoint payments. [Settlement.charge](formal/Strip/Settlement.lean) proves $C\ge2m-4$ at width 18. Combining with the six certified families and the fixed witnesses supplies the hypotheses of [Results](formal/Strip/Results.lean).
5. [CombAccounts](formal/Strip/CombAccounts.lean) separately checks complete row accounts for all three repeating combs. The main proof charges the original tree directly and needs neither the general Ledger.Coverage hypothesis nor a frontier scan.

## What the statements prove

| Statement | Evidence and scope |
|---|---|
| Eventual affinity on each residue class modulo some positive even stride | [Grid](formal/Strip/Grid.lean) and [Main](formal/Strip/Main.lean) start with the actual rectangular grid and quantify over all positive fixed widths and budgets. Different progressions may have different slopes. |
| A single rational slope on odd heights | [Drift](formal/Strip/Drift.lean) and [Jump](formal/Strip/Jump.lean) give equivalent one-sided conditions. The existence of a common slope for a specific width needs a proof of the condition. |
| Earliest start and least period | [Converse](formal/Strip/Converse.lean) and [Cycles](formal/Strip/Cycles.lean) classify the pairs once the scaled error is sublinear. |
| 25 fixed lower-bound obligations | [Examples](formal/Strip/Examples.lean), [Short](formal/Strip/Short.lean), [Medium](formal/Strip/Medium.lean), [Tall](formal/Strip/Tall.lean), [Large](formal/Strip/Large.lean) and [Verified](formal/Strip/Verified.lean) use explicit contradictions, single-release completions and one budget transfer. |
| Six repeating families | [Cuts](formal/Strip/Cuts.lean), [Splice](formal/Strip/Splice.lean), [Stairs](formal/Strip/Stairs.lean) and [Combs](formal/Strip/Combs.lean) supply all remaining certificates. [Lower](formal/Strip/Lower.lean) gives both lower bounds at every odd height from 3. |
| Upper bound and sharp example | [Cost](formal/Strip/Cost.lean) proves $3p\le 2mn+2$ by combining release witnesses on free components. [Sharp](formal/Strip/Sharp.lean) gives $H_j(3,18)=36$ for $j\ge 2$. |
| Rates for each fixed $j\ge3$ | At odd heights from 3, $-8\le H_j(m,15)-10m\le0$ and $-10\le H_j(m,18)-12m\le0$. Both errors have periodic tails. |
| Gap slopes and periods | [Focus](formal/Strip/Focus.lean) and [Lower](formal/Strip/Lower.lean) give equivalent one-sided criteria. [Fifteen](formal/Strip/Fifteen.lean) and [Eighteen](formal/Strip/Eighteen.lean) prove slopes $1$ and $2/3$ and eventual periodicity of the scaled errors unconditionally. |
| Full exact gap formulas | Lower.profile15 and Lower.profile18 still require [upper-bound evidence](formal/Strip/Bridge.lean), including short heights and coverage of the scans. [Prune](formal/Strip/Prune.lean) proves two local restrictions. |

The four lists of fixed-height statements concern **attainable weights**. Two lower bounds alone do not determine the difference of two optima. This repository studies constrained extensions on a specified graph family. It makes no claim to prove the Four-Colour Theorem.

## Reproduce

Use Python 3.10 or newer, C++17, Node.js 20 or newer for the viewer test and Lean 4.22.0 with its bundled standard library and cadical executable. Run from the root of this independent branch.

```sh
git clone --single-branch --branch formal/lean422-coverage18-20261229 \
  https://github.com/Qinzi27/four-color-edge-recursion.git framed-strip
cd framed-strip
git rev-parse HEAD
python3 -B -O formal/period/check_period.py --lean "$(command -v lean)" \
  --check outputs/odd-formal-period18-2026-12-29-r1.json

# Earlier independent targets
python3 -B -O formal/witness/replay.py
python3 -B -O formal/witness/three.py
python3 -B -O formal/witness/fixed.py
python3 -B -O formal/witness/cuts_lean.py
python3 -B -O formal/witness/repeats.py
python3 -B -O formal/witness/prune_oracle.py
python3 -B -O formal/witness/viewer.py
node formal/wide/view-test.mjs
python3 -B formal/check.py
python3 -B formal/witness/negative.py
python3 -B formal/witness/window_negative.py
```

With an explicit compiler, pass `--lean /path/to/lean` to each of the last three commands. The checker builds 136 modules in a new directory, treats warnings as errors and checks all 728 entries of [the declaration list](formal/Strip.lean). Only subsets of `propext`, `Classical.choice` and `Quot.sound` are accepted. Check the exact commit and the `"kernel": "pass"` output of its successful run. The separate negative test compiles the original fragment and demands rejection of a changed colour and an incorrect count at the expected proof lines. The additional local window test exercises five invalid traces and three weakened statements admitting local models. The negative-control script also compiles the six-row splice counterexample and audits its four declarations separately. The source screen alone always reports `"kernel": "not_run"`.

For the shorter list and the separate two-colour implication, the following local checks require extra time and memory. The contraction proof alone can produce a temporary compiled file larger than 1 GiB. The 129-module contraction build shares most dependencies with the main target.

```sh
python3 -B -O formal/witness/anchor_counts.py
python3 -B formal/witness/board_check.py --lean /path/to/lean
python3 -B formal/extra/check_full.py --lean /path/to/lean
python3 -B formal/witness/two_small.py --lean /path/to/lean
python3 -B -O formal/witness/upper_pairs.py --json
python3 -B -O formal/witness/middle.py --json
python3 -B formal/track/check_track.py --lean /path/to/lean
python3 -B formal/rim/check_rim.py --lean /path/to/lean
python3 -B formal/corner/check_corner.py --ends --lean /path/to/lean
python3 -B formal/shapes/check_shapes.py --lean /path/to/lean
python3 -B -O formal/shapes/search/check_e2.py --cadical /path/to/cadical
```

The [archive hashes](formal/witness/PLAN.md) and all finite inputs needed for replay are included. To explore an individual cell, open `docs/WideProof.html` locally after cloning or downloading the source archive. No server is needed.

## 中文阅读指南

先读[数学定义和一般证明](docs/FORMAL-2026-12-28.md)，再看[十五、十八列逐格证书](docs/WIDE_CERTIFICATES-2026-12-28.md)。查看器下载后可离线使用。颜色预算只约束指定格，补全仍用全部四色，边框不计入极值。

本分支的[十八列证明](formal/period/README.md)已在 Lean 中消去几何覆盖前提，并从格图定义证明全部 38 项上界。奇数高 $m\ge23$ 时三色极值恰为 $12m-10$。奇数高 $m\ge67$ 时，六行位移使二色极值增加 68，使差值增加 4。因此差值余项最小正偶周期为 6 行。最早奇起点介于 17 与 67 之间。证明它恰为 25 仍缺 11 次二色比较。

[原三色归约](formal/shapes/MIDDLE.md)和[局部配色核查](formal/shapes/COLOUR.md)保留历史论证。新定理、证明依赖、可重放证书与独立整板计算各自列出，以最新提交中 [Verified18](formal/period/Strip/Verified18.lean) 的定理类型为准。

AI assistance was used for mathematical exploration, writing, proof translation and testing. The proof terms, finite checkers and remaining hypotheses are provided for independent review.
