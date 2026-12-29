# 十八列整板费用 31 的实验 / Whole-board tests at width 18 and budget 31

14 个预定高度的 CNF 均不可满足。独立程序逐条检查了 3,035,871 个 RUP 推导和
306,459,703 个提示。这里提供的是外部实验，[WholeProjection](../Strip/WholeProjection.lean) 已从真实棋盘推出同一棵树上的五块费用、切线及释放约束。由这些条件生成具体 CNF 的程序和本节的 RUP 回放仍在 Lean 内核之外。

All 14 scheduled formulas were refuted. This is an external computation.
The mathematical conditions are now necessary by a Lean proof.
The code emitting the clauses and the independent verifier remain
outside the Lean kernel. The solver's
exit code alone cannot certify any case.

## 复现 / Reproduction

Use Python 3.10 or later, C++17 and Lean 4.22.0 with its bundled CaDiCaL
2.1.2. No Python packages are required. From the repository root, compare against the [recorded run](../../../outputs/odd-18-whole-2026-12-29-r1.json).

```sh
python3 -B -O formal/period/whole/whole.py --lean "$(command -v lean)" --jobs 3 \
  --check outputs/odd-18-whole-2026-12-29-r1.json
```

The script compiles the C++ checker, runs one positive and two negative
controls, then schedules the heights in the order fixed in `plan.txt`.
The checker rejects one proof with an invalid final reason and one
missing the empty clause. It reads each CNF independently. To justify
each new clause it assumes all the literals false, follows positive
hints through active earlier clauses, and requires a conflict by unit
propagation. It also checks deletions, consecutive identifiers, the
empty conclusion and the final status line. It accepts no RAT steps.
The driver requires solver exit code 20 and exact agreement with the
recorded JSON under `--check`, including SHA-256 hashes of both sources,
the input CNFs and all solver streams. Temporary CNFs are removed.
Proof streams go directly to the checker.

脚本会自动编译独立校验器。用 `--jobs 1` 可减少内存占用。省略 `--check` 及其文件名
即可在标准输出得到新报告。证书按流处理，不保留总计 2,627,816,346 字节的原始日志。

## 结果 / Results

每行均已推出空子句。下表按高度排序。Each line ended in a checked empty clause.
The pin count gives the threshold used to derive the budget. It is
not an additional cardinality condition in the formula.

| 高度 m | Pins | Variables | Clauses | RUP additions | Hints | Stream bytes |
|---:|---:|---:|---:|---:|---:|---:|
| 23 | 267 | 11,238 | 86,074 | 160,259 | 9,130,052 | 78,434,776 |
| 25 | 291 | 12,162 | 93,204 | 169,166 | 10,442,175 | 87,711,842 |
| 27 | 315 | 13,090 | 100,342 | 168,183 | 11,905,475 | 100,337,596 |
| 29 | 339 | 13,998 | 107,440 | 181,099 | 13,100,884 | 109,973,168 |
| 31 | 363 | 14,934 | 114,594 | 187,861 | 14,978,749 | 128,161,445 |
| 33 | 387 | 15,866 | 121,740 | 179,075 | 13,047,845 | 112,117,521 |
| 35 | 411 | 16,768 | 128,826 | 184,847 | 14,800,558 | 128,328,674 |
| 37 | 435 | 17,684 | 135,940 | 232,798 | 22,936,283 | 196,604,176 |
| 39 | 459 | 18,622 | 143,098 | 208,639 | 18,579,547 | 161,112,603 |
| 41 | 483 | 19,560 | 150,256 | 239,973 | 26,343,975 | 228,148,850 |
| 43 | 507 | 20,498 | 157,414 | 211,611 | 22,643,919 | 194,155,191 |
| 45 | 531 | 21,406 | 164,512 | 246,454 | 32,024,042 | 271,361,656 |
| 47 | 555 | 22,308 | 171,598 | 238,931 | 26,854,750 | 234,242,309 |
| 81 | 963 | 37,936 | 292,648 | 426,975 | 69,671,449 | 597,126,539 |

Repeated runs on the original host, with Python 3.13 in optimized and
normal mode and three workers, matched the recorded refutations. In a separate manual test the last line
before solver status in the height 23 stream was
`246333 0 246332 246304 246017 214598 0`. Removing the final hint
`214598`, or removing the entire line, while leaving the UNSAT status
intact, caused rejection at addition 160,259 in both cases.

多轮复算的证书摘要一致。另在高度 23 的真实证书中分别删除最后一个提示和删除整个空子句推导，两次均被拒绝。脚本内置的两个负控制使用短样本，独立于这次手工破坏测试。

## 棋盘投影 / Projection to necessary conditions

The base lemmas are in commit `7b6a506`. See also [WholeBudget](../Strip/WholeBudget.lean), [InteriorCuts](../Strip/InteriorCuts.lean) and [ReleasePair](../Strip/ReleasePair.lean).
Coordinates start at one. Variables outside the board read as false.

1. **费用上界 / Fee bound.** For a minimal obstruction with at least
   `p = 12m − 9` pins, `RowLedger.identity` gives
   `total ≤ 36m + 2 − 3(12m − 9) = 29`. By `TurnFee.sharpBound` the
   sum of sharp fees over all sites is at most `29 + 2 = 31`.
   Write `h,v` for the horizontal and vertical tree neighbour counts,
   `r` for the boundary flag, and `z` for the number of incident unit
   squares with the other three sites in the tree. The fee of a tree
   site is `r + 2 − h − v + hv`. Off the tree it is 2 if `h + v = 0`
   and `max(0, h + v − 1 − z)` otherwise. This matches `LocalNine.exact`.
   The encoder checks the compressed lower bounds against all 512 local
   patterns for each of the two values of `r`.
2. **角与中央 / Corners and middle.** Each 8×8 corner contributes at least
   six by the argument of `SevenCornerGrid.smallBox` before enlargement
   (`RimFork.both`, `SixCornerGrid.lower` with `SixCorner.sharp`, then
   `TurnFee.le_sharp`). Enlarge each to 11×9. The remaining `m − 22`
   rows form a fifth group. Reflect vertically to place the cheaper
   end first and horizontally to place its cheaper half first.
   With group sums `a,b,c,d,e`, we have `6 ≤ a ≤ b`, `a+b ≤ 15`,
   hence `a ≤ 7` and `b ≤ 9`. Each of `c,d` is at most `31 − 3×6 = 13`
   and `e ≤ 31 − 4×6 = 7`. Use binary trees of unary thresholds in the
   five groups. Only forward implications are needed, since setting
   every threshold to its exact value witnesses the encoding of a
   real board. Forbid every weak composition of eight among the five
   excesses `a−6,b−6,c−6,d−6,e`. There are `C(12,4) = 495`.
3. **横切与纵切 / Interior cuts.** Two tree-free rows at an end would
   make the outer row cost `2×18 = 36 > 31`. Two tree-free columns
   at a side would make the outer column cost `2m ≥ 46 > 31`.
   Thus connectedness requires a tree edge across every row cut
   after rows `2,…,m−2` and every column cut after columns `2,…,16`.
   The four corners are tree-free by `Tight.noCorner`.
4. **配色 / Palette.** As in `LocalNine.palette`, normalize the frame
   colour to 0 and the excluded pin colour to either 0 or 3. For a
   real board, set the contact flag precisely at non-tree neighbours
   of tree sites. These sites are pins by closure. Adjacent contacts
   have different colours. At each tree site the four incident labels
   differ, using 0 at the frame, shared labels on tree edges and the
   pin colour toward each contact. Each boundary contact and each of
   the eight selected contacts gets its own possible replacement colour,
   different from the original colour and the retained adjacent pins.
   Boundary colours and their replacements avoid 0.
5. **单点释放后的邻格 / Reading a neighbour after a release.** For
   `(p,q) = ((8,1),(7,1))` and `((7,16),(7,15))` and their horizontal
   and vertical reflections, use a complete recolouring after releasing
   only the contact pin `p`. Read both the replacement at `p` and the
   colour at `q` in that same recolouring. The latter must differ from
   the former and from every other adjacent retained contact colour.
   It must also avoid 0 on the boundary. If `p` is not a contact the
   neighbour can be chosen freely subject to the frame restriction.
   These eight tests strengthen the local palette conditions. They rely
   on single-pin minimality and do not require simultaneous release
   or assume that `q` is a hole.

其中关键的额外条件是第 5 项。每次只释放一个接触固定点，并从同一张重着色的棋盘读取该点和指定邻格的颜色。八次测试互相独立。第 1 项给出费用上界，第 2 项把四角总下界 24 之外的余量压到 7，第 3 项由连通性保证所有内部切口均有树边跨越。实验没有把任意横向反射与纵向反射后的配色强行等同，也没有约束不同释放所给的重着色一致。
