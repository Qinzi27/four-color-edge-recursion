# Framed strip proofs in Lean 4.22.0

This standalone verification branch contains only the formal project and its build instructions.
It uses the standard library bundled with Lean, without Mathlib. Run `python3 -B formal/check.py`
with Lean 4.22.0 and Python 3.10 or newer. The build checks the imports, compiles all files from
source and audits the reported dependencies of 61 public results. A source-only scan does not
certify type correctness.

Start with [Grid.lean](formal/Strip/Grid.lean) for the framed-board model and
[Main.lean](formal/Strip/Main.lean) for the eventual affine theorem. The odd-height
common-slope criterion is in [Converse.lean](formal/Strip/Converse.lean).
[Drift.lean](formal/Strip/Drift.lean) proves that a one-sided upper bound on two-row jumps suffices for a rational slope and periodic error.
The exact values in [Bridge.lean](formal/Strip/Bridge.lean) are **conditional** on
the witness data, short upper bounds, graph coverage and scan certificates.
The numerical archives and separate research manuscripts are outside this branch.

本分支仅用于独立核验形式化工程。棋盘补全允许全部四色，预算仅限制指定点的用色。
具体宽度的数值证书仍须单独核验。只有工作流成功输出 `"kernel": "pass"` 才表示
本次源码已通过 Lean 编译和公理检查。
