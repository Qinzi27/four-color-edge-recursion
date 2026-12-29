# Minimal precolouring conflicts on framed grids

**Lean 4.22.0 · fixed-width growth · explicit witnesses at widths 15 and 18**

A rectangular grid is surrounded by one frame of colour 2 (index 1 in Lean’s zero-based palette). At most $j$ colours may appear on prescribed cells. A completion may use all four colours. A conflict has no completion, but every single-pin deletion has a completion. We maximise the number of prescribed cells in such a conflict. The frame contributes nothing to this number.

[Proof from the grid definition](docs/FORMAL-2026-12-28.md) · [Witnesses and upper-bound hypotheses](docs/WIDE_CERTIFICATES-2026-12-28.md) · [Offline proof explorer](docs/WideProof.html) · [Build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-anchor18-20261229)

[Boundary proof and rate reduction](docs/BOUNDARY-2026-12-28.md) · [Six families and three-colour rates verified at fc40740](https://github.com/Qinzi27/four-color-edge-recursion/actions/runs/52279297939) · [Report for that commit](outputs/odd-formal-kernel-2026-12-28-r6.json)

The earlier report covers 40 modules, 160 declaration checks and 45 digests. The [current macOS kernel report](outputs/odd-formal-darwin-2026-12-29-anchor18-r5.json) records 194 modules, 911 declarations and 199 source digests. Compare its digests with the output of the source audit for the checkout under review. [The preceding 188-module build at 6ef3afc](https://github.com/Qinzi27/four-color-edge-recursion/actions/runs/52511419358) verifies the previous 51-case reduction. The 41-case result below uses the newer sources.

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
* For some positive integer $k$, every sufficiently large odd $m$ satisfies $\Delta(m+6k)=\Delta(m)+4k$. This establishes the slope $2/3$. The next section gives explicit sufficient conditions for the exact period and first height.

For an audit of this checkout use the run at its exact commit in [build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-anchor18-20261229). The verification script checks each public declaration's transitive axiom dependencies.

### The three-colour recurrence from height 121

[Proof and audit boundaries · 中文推导](formal/ANCHOR18.md) · [Refined 38-height ledger](formal/Strip/SharpLedger.lean) · [Counts by height](outputs/odd-18-sharp-2026-12-29.csv) · [Local checks](outputs/odd-18-local-audits-2026-12-29.json)

Write $E(m)=H_3(m,18)+10-12m$. For odd $m\ge23$, $0\le E(m)\le2$. It is nondecreasing from height 77 and constant from 121. In particular, **for every odd $m\ge121$**,

$$
H_3(m+2,18)=H_3(m,18)+24.
$$

[SharpLedger.recurrence](formal/Strip/SharpLedger.lean) proves this from the grid. The proof replaces 15 interior rows by 13 while preserving the actual terminal colours and every necessary single-pin release. [The insertion argument](formal/PLATEAU18.md) supplies the reverse inequality. The sufficient threshold 121 need not be optimal.

The formula $H_3(m,18)=12m-10$ for all odd $m\ge23$ is equivalent to the original 38 checks, with no further geometric premise. [CrossCap](formal/Strip/CrossCap.lean) excludes 152 of the 228 candidate weights by proving $H_3(m,18)\le12m-8$ for every $m\ge23$. At a total fee at most 23 the tree must cross the central cut in the first or last eight rows. The eleven-row region at that end would then require at least 14 units while at most 13 are available. Of the remaining 76 weights, 35 reduce to checks at height 127. **The exact three-colour formula still needs 41 exclusions at 23 heights.** The period route can drop weight 267 at height 23. [SharpLedger.periods](formal/Strip/SharpLedger.lean) requires 40 three-colour exclusions and the separate two-colour tests. Neither set of inputs is certified in full. [GapAnchor.periods](formal/Strip/GapAnchor.lean) gives an alternative exact criterion allowing errors to cancel.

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

[FiniteTail](formal/Strip/FiniteTail.lean) proves the two optimum formulas above equivalent to bounded checks on actual maxima and also to existence of local potentials for an [exact two-sided row relation](formal/Strip/LocalPath.lean). This removes the need to assume the coverage of an unspecified scan in the new route. These older cutoffs have 403 digits. The three-colour test now only needs heights through 127. The finite checks remain open in Lean, as does construction of the two tables. [A separate example](formal/witness/SeamFailure.lean) shows why the compressed cut must handle releases in the seam itself.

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

Use Python 3.10 or newer, Node.js 20 or newer for the viewer test and Lean 4.22.0 with its bundled standard library and cadical executable. Run from the root of this independent branch.

```sh
git clone --single-branch --branch formal/lean422-anchor18-20261229 \
  https://github.com/Qinzi27/four-color-edge-recursion.git framed-strip
cd framed-strip
git rev-parse HEAD
python3 -B -O formal/witness/short_word.py --check
python3 -B -O formal/witness/short_audit.py
python3 -B -O formal/witness/height_audit.py
python3 -B -O formal/witness/fee_audit.py
python3 -B -O formal/witness/sharp_audit.py
python3 -B -O formal/witness/replay.py
python3 -B -O formal/witness/three.py
python3 -B -O formal/witness/fixed.py
python3 -B -O formal/witness/cuts_lean.py
python3 -B -O formal/witness/repeats.py
python3 -B -O formal/witness/prune_oracle.py
python3 -B -O formal/witness/viewer.py
node formal/wide/view-test.mjs
python3 -B -O formal/witness/six_audit.py
python3 -B -O formal/witness/cross_audit.py
python3 -B -O formal/witness/board_check.py
python3 -B formal/check.py
python3 -B formal/witness/negative.py
python3 -B formal/witness/window_negative.py
```

With an explicit compiler, pass `--lean /path/to/lean` to each of the last six commands. The checker builds 194 modules in a new directory, treats warnings as errors and checks all 911 entries of [the declaration list](formal/check.py) in eight audit modules. Only subsets of `propext`, `Classical.choice` and `Quot.sound` are accepted. Check the exact commit and the `"kernel": "pass"` output of its successful run. The separate negative test compiles the original fragment and demands rejection of a changed colour and an incorrect count at the expected proof lines. The additional local window test exercises five invalid traces and three weakened statements admitting local models. The negative-control script also compiles the six-row splice counterexample and audits its four declarations separately. The source screen alone always reports `"kernel": "not_run"`.

The [archive hashes](formal/witness/PLAN.md) and all finite inputs needed for replay are included. To explore an individual cell, open `docs/WideProof.html` locally after cloning or downloading the source archive. No server is needed.

## 中文阅读指南

先读[数学定义和一般证明](docs/FORMAL-2026-12-28.md)，再看[十五、十八列逐格证书](docs/WIDE_CERTIFICATES-2026-12-28.md)。查看器下载后可离线使用。颜色预算只约束指定格，补全仍用全部四色，边框不计入极值。

25 项固定目标和六族重复板给出全部奇数高度下界。[边界计数和增长率](docs/BOUNDARY-2026-12-28.md)从逐点释放出发，得到通用上界、三行十八列精确值、两种宽度的三色增长率，以及差值周期与二色上界的等价条件。十五列的新证明已从原始格图推出奇高 $m\ge7$ 时 $H_2\le9m+2$，以及差值斜率为一、余项最终周期。十八列现已证明[两个余项的峰值可以在有限范围内取得](formal/FINITE18.md)，并给出直接基于原始棋盘的检验条件。最小正偶周期 6 和最早奇起点 25 的推论仍需通过这两组检验，或提交等价的两张局部势表。独立分支只含核验材料，须按具体提交查看构建结果。

[十八列的无条件递推和上界清单](formal/ANCHOR18.md)给出 $H_3(m+2,18)=H_3(m,18)+24$，对全部奇数 $m\ge121$ 成立。原先的大高度追加检验已消去。38 个高度各排除了最高四档，余下 76 项中有 35 项可转移到高度 127。三色完整公式还需 23 个高度的 41 项直接检验。只证周期与起点可减少到 40 项，并需另证二色上界。最小周期 6、最早起点 25 的完整无条件证明仍未完成。

AI assistance was used for mathematical exploration, writing, proof translation and testing. The proof terms, finite checkers and remaining hypotheses are provided for independent review.
