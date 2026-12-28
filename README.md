# Minimal precolouring conflicts on framed grids

**Lean 4.22.0 · fixed-width growth · explicit witnesses at widths 15 and 18**

A rectangular grid is surrounded by one frame of colour 2. At most $j$ colours may appear on prescribed cells. A completion may use all four colours. A conflict has no completion, but every single-pin deletion has a completion. We maximise the number of prescribed cells in such a conflict. The frame contributes nothing to this number.

[Proof from the grid definition](docs/FORMAL-2026-12-28.md) · [Witnesses and upper-bound hypotheses](docs/WIDE_CERTIFICATES-2026-12-28.md) · [Offline proof explorer](docs/WideProof.html) · [Build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-framed-strip-20261228)

[Boundary proof and rate reduction](docs/BOUNDARY-2026-12-28.md) · [Six families and three-colour rates verified at fc40740](https://github.com/Qinzi27/four-color-edge-recursion/actions/runs/52279297939) · [Report for that commit](outputs/odd-formal-kernel-2026-12-28-r6.json)

The linked report covers 40 modules, 160 declaration checks and 45 digests. For the larger-budget generalization and the gap criteria below, use the run matching the exact checkout in the build history. The reports refer to immutable commits.

## Odd-height bound at every width

[Settlement.uniform](formal/Strip/Settlement.lean) proves that for **every** width $n\ge4$ and every odd height $m\ge5$,
$$
3H_2(m,n)\le 2(n-1)m+6.
$$
At width 15 this gives $3H_2(m,15)\le28m+6$. It still leaves a gap to the coefficient $27$ needed in this normalization.

A row with a single tree cell at one of its two ends needs special care. [SideCount](formal/Strip/SideCount.lean) uses a three-column step at widths zero and one modulo three. For the other widths, [ReachSide](formal/Strip/ReachSide.lean) uses a cut in the critical tree to force two successive vertical edges on the same side. [Single](formal/Strip/Single.lean) then forces a turn either towards a known pin or away from the occupied side. [Outward](formal/Strip/Outward.lean) excludes both directions.

## Width 18 on odd heights

[The theorem statements](formal/Strip/Eighteen.lean) start from the grid optima. Write $\Delta(m)=H_3(m,18)-H_2(m,18)$. For odd $m\ge7$ the conclusions are

$$
3H_2(m,18)\le34m+6,\qquad -36\le3\Delta(m)-2m\le53.
$$

* For $m=3q$ in this range, $H_2(m,18)=34q+2$. For example, $H_2(9,18)=104$.
* Both $3H_2(m,18)-34m$ and $3\Delta(m)-2m$ have periodic tails on odd heights.
* For some positive integer $k$, every sufficiently large odd $m$ satisfies $\Delta(m+6k)=\Delta(m)+4k$. This establishes the slope $2/3$. Proving $k=1$ works, determining the first valid height and evaluating the other residue classes need more evidence.

For an audit of this checkout use the run at its exact commit in [build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-framed-strip-20261228). The verification script checks each public declaration's transitive axiom dependencies.

### Exact onset and gap tests at width 18

Write $d_j=H_j-L_j$ for the signed difference between the maximum and the certified lower witness of budget $j$, and $D=d_3-d_2$. [Offsets](formal/Strip/Offsets.lean) proves the exact decomposition and a periodic tail for $D$. The proposed formula holds at a given odd height if and only if the two deficits agree there. [Endpoint.offsets](formal/Strip/Endpoint.lean) shows that the least positive even period is 6 with earliest odd start 25 if and only if both of the following hold.

* $D$ is separately constant on the three progressions starting at 25, 27 and 29 with step six.
* $D(23)\ne D(29)+2$.

These are equivalent criteria. Their right-hand conditions remain to be proved. A combined upper bound of 577 on $H_3(23,18)+H_2(29,18)$ would suffice for the second test.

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
| Gap slopes and periods | [Focus](formal/Strip/Focus.lean) and [Lower](formal/Strip/Lower.lean) give equivalent one-sided criteria. Width 18 is settled above. The slope-one criterion at width 15 still needs an upper estimate on $H_2(m,15)-9m$. |
| Full exact gap formulas | Lower.profile15 and Lower.profile18 still require [upper-bound evidence](formal/Strip/Bridge.lean), including short heights and coverage of the scans. [Prune](formal/Strip/Prune.lean) proves two local restrictions. |

The four lists of fixed-height statements concern **attainable weights**. Two lower bounds alone do not determine the difference of two optima. This repository studies constrained extensions on a specified graph family. It makes no claim to prove the Four-Colour Theorem.

## Reproduce

Use Python 3.10 or newer, Node.js 20 or newer for the viewer test and Lean 4.22.0 with its bundled standard library. Run from the root of this independent branch.

```sh
git clone --single-branch --branch formal/lean422-framed-strip-20261228 \
  https://github.com/Qinzi27/four-color-edge-recursion.git framed-strip
cd framed-strip
git rev-parse HEAD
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
```

With an explicit compiler, pass `--lean /path/to/lean` to each of the last two commands. The checker builds 41 modules in a new directory, treats warnings as errors and checks all 165 entries of [the declaration list](formal/Strip.lean). Only subsets of `propext`, `Classical.choice` and `Quot.sound` are accepted. Check the exact commit and the `"kernel": "pass"` output of its successful run. The separate negative test compiles the original fragment and demands rejection of a changed colour and an incorrect count at the expected proof lines. The source screen alone always reports `"kernel": "not_run"`.

The [archive hashes](formal/witness/PLAN.md) and all finite inputs needed for replay are included. To explore an individual cell, open `docs/WideProof.html` locally after cloning or downloading the source archive. No server is needed.

## 中文阅读指南

先读[数学定义和一般证明](docs/FORMAL-2026-12-28.md)，再看[十五、十八列逐格证书](docs/WIDE_CERTIFICATES-2026-12-28.md)。查看器下载后可离线使用。颜色预算只约束指定格，补全仍用全部四色，边框不计入极值。

25 项固定目标和六族重复板给出全部奇数高度下界。[边界计数和增长率](docs/BOUNDARY-2026-12-28.md)从逐点释放出发，得到通用上界、三行十八列精确值、两种宽度的三色增长率，以及差值周期与二色上界的等价条件。完整逐高度差值仍需要对应的上界证据。独立分支只含核验材料，须按具体提交查看构建结果。

AI assistance was used for mathematical exploration, writing, proof translation and testing. The proof terms, finite checkers and remaining hypotheses are provided for independent review.
