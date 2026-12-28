# Minimal precolouring conflicts on framed grids

**Lean 4.22.0 · fixed-width growth · explicit witnesses at widths 15 and 18**

A rectangular grid is surrounded by one frame of colour 2. At most $j$ colours may appear on prescribed cells. A completion may use all four colours. A conflict has no completion, but every single-pin deletion has a completion. We maximise the number of prescribed cells in such a conflict. The frame contributes nothing to this number.

[Proof from the grid definition](docs/FORMAL-2026-12-28.md) · [Witnesses and upper-bound hypotheses](docs/WIDE_CERTIFICATES-2026-12-28.md) · [Offline proof explorer](docs/WideProof.html) · [Build history](https://github.com/Qinzi27/four-color-edge-recursion/actions/workflows/framed-strip-lean.yml?query=branch%3Aformal%2Flean422-framed-strip-20261228)

[Successful proof build](https://github.com/Qinzi27/four-color-edge-recursion/actions/runs/52267448153) · [Machine-readable report](outputs/odd-formal-kernel-2026-12-28-r4.json)

The report records proof commit [7cc5de2](https://github.com/Qinzi27/four-color-edge-recursion/commit/7cc5de27f4ff1a45ba1e42e991ae66b151dad083). Its 32 digests cover all Lean sources and the build files listed in the report. The hashes of the two finite archives appear separately in the replay plan.

## What the statements prove

| Statement | Evidence and scope |
|---|---|
| Eventual affinity on each residue class modulo some positive even stride | [Grid](formal/Strip/Grid.lean) and [Main](formal/Strip/Main.lean) start with the actual rectangular grid and quantify over all positive fixed widths and budgets. Different progressions may have different slopes. |
| A single rational slope on odd heights | [Drift](formal/Strip/Drift.lean) and [Jump](formal/Strip/Jump.lean) give equivalent one-sided conditions. The existence of a common slope for a specific width needs a proof of the condition. |
| Earliest start and least period | [Converse](formal/Strip/Converse.lean) and [Cycles](formal/Strip/Cycles.lean) classify the pairs once the scaled error is sublinear. |
| 25 fixed lower-bound obligations | [Examples](formal/Strip/Examples.lean), [Short](formal/Strip/Short.lean), [Medium](formal/Strip/Medium.lean), [Tall](formal/Strip/Tall.lean), [Large](formal/Strip/Large.lean) and [Verified](formal/Strip/Verified.lean) use explicit contradictions, single-release completions and one budget transfer. |
| Six repeating families | [Proof archive replay](formal/witness/replay.py) checks the finite data. [Wide](formal/Strip/Wide.lean) proves how a cut and repeatable completions suffice for all positive repetition counts. The six concrete template certificates remain explicit hypotheses in Lean. |
| Exact formulas and least periods for widths 15 and 18 | [Verified](formal/Strip/Verified.lean) also requires the appropriate [upper-bound evidence](formal/Strip/Bridge.lean). In particular, its hypotheses include the short-height upper bounds and coverage by the scans. |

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
python3 -B -O formal/witness/viewer.py
node formal/wide/view-test.mjs
python3 -B formal/check.py
python3 -B formal/witness/negative.py
```

With an explicit compiler, pass `--lean /path/to/lean` to each of the last two commands. The checker builds 27 modules in a new directory, treats warnings as errors and checks all 108 entries of [the declaration list](formal/Strip.lean). Only subsets of `propext`, `Classical.choice` and `Quot.sound` are accepted. Check the exact commit and the `"kernel": "pass"` output of its successful run. The separate negative test compiles the original fragment and demands rejection of a changed colour and an incorrect count at the expected proof lines. The source screen alone always reports `"kernel": "not_run"`.

The [archive hashes](formal/witness/PLAN.md) and all finite inputs needed for replay are included. To explore an individual cell, open `docs/WideProof.html` locally after cloning or downloading the source archive. No server is needed.

## 中文阅读指南

先读[数学定义和一般证明](docs/FORMAL-2026-12-28.md)，再看[十五、十八列逐格证书](docs/WIDE_CERTIFICATES-2026-12-28.md)。查看器下载后可离线使用。颜色预算只约束指定格，补全仍用全部四色，边框不计入极值。

请区分固定棋盘的下界、六族的有限数据重放及两类上界的覆盖假设。25 个固定目标对应 24 块直接证明的棋盘，另一个由放宽预算得到。真实极值的精确差值仍需要全部模板和相应上界。这个独立分支只包含核验材料。构建工作流按提交记录核验结果。

AI assistance was used for mathematical exploration, writing, proof translation and testing. The proof terms, finite checkers and remaining hypotheses are provided for independent review.
