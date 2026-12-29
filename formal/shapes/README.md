# Charge 26 at width 18 · 十八列的第二档反例

**Updated criterion.** [The middle intervals](MIDDLE.md) cut the entire three-colour list to 20 pairs at 14 heights, including only six upper counts. Nineteen mixed counts suffice for the period route with the two-colour bounds. The 43-pair intermediate list below explains the local shape search. Its 19 upper counts are a different list.

[Previous reduction](../CORNER18.md) · [Exact statements](Strip/EndShapeTests.lean) · [Lean build](check_shapes.py) · [External search](search/check_e2.py)

The frame has a fixed colour. At most three colours are used on pins, and four are available for completion. The maximum pin count $H_3$ is taken over conflicts in which releasing any one pin permits a completion. Let $m\ge23$ be the height, $p$ the number of pins and $e=p-(12m-10)$.

**Kernel result.** The 43 remaining tests split into 24 single-count tests with $e=1$ and 19 tests with $e=2$ admitting the restrictions below. No external search result is an assumption in this equivalence. **External result.** A separate exhaustive calculation rules out the two types of end needed for $e=2$. The [separate colour proof](COLOUR.md) now excludes all 2,079 rejected prefixes in Lean. The enumeration coverage remains open. This directory does not certify the sharp period or onset unconditionally.

## 1. Index arithmetic · 按费用分组

The previous bound gives $e\le2$. In the last-failure reduction, the early odd heights must satisfy $2m+21e\le158$. For $e=1$ this gives $m\le68.5$, hence $23,25,\ldots,67$ and the separate last test 121. For $e=2$ it gives $m\le58$, hence $23,25,\ldots,57$ and 121. The numbers of tests are
$(67-23)/2+1+1=24$ and $(57-23)/2+1+1=19$.
The only counts at height 121 are $12\cdot121-9=1443$ and $12\cdot121-8=1444$.

[EndShapeTests.pattern](Strip/EndShapeTests.lean) proves that attainment of $12m-8$ on a real board is equivalent to a real witness carrying the additional local data. Its reverse implication retains the board. A surviving local mask by itself need not be realizable. [EndShapeTests.compact and original](Strip/EndShapeTests.lean) relate the two lists to the all-height formula and the original 38 tests respectively.

原 38 个高度各六档，共 228 组。已在内核统一排除其中 152 组。将增删行、最后一次反例和端部上界合用，余下任务等价于 $24+19=43$ 组。下文只讨论其中的 19 组。两个层次要区分。Lean 已证明若有真实反例，端部必出现下述例外。[局部配色证明](COLOUR.md)已核验 2,079 个具体前缀。仍需形式化证明几何枚举覆盖全部例外。

## 2. Fees and contacts · 计费及六列切口

For the $e=2$ count,
$$
C=36m+2-3p=36m+2-3(12m-8)=26,\qquad C+2=28.
$$

Use the [full redistributed charge](../corner/Strip/TurnFee.lean). At a tree vertex with vertical and horizontal degrees $v,h$ the charge is the rim indicator plus $2-v-h+vh$. For $v=0,1,2$ the latter equals $2-h,1,h$. In particular $h=1$ always pays one, and $h,v>0$ also pays at least one. A site with no tree neighbour outside the tree costs two. A supported non-tree site pays its degree minus one minus the number of bends opposite it.

[LocalNine](Strip/LocalNine.lean) derives the charge from the nine bits of the surrounding square, with off-board positions zero. For each of the four orientations, a half of eleven rows and nine columns costs the sum of 99 such charges. The necessary input has twelve rows and ten columns. The two planes of reflection preserve the two degrees and permute the four diagonal terms. Each half costs at least 6. By [CapEndCost](Strip/CapEndCost.lean), the two ends are disjoint, each costs at least 12 and together they cost at most 28. Thus each costs at most $28-12=16$.

At either end of cost at most 13 the two halves cost at most 6 and 7 after choosing the cheaper side first. [EndPatterns.quiet13](Strip/EndPatterns.lean) uses the [three seam lemmas](../ends/Strip/SevenCornerKernel.lean) on that end alone. In the outer row the tree occupies precisely the centres $2,5,8,11,14,17$ in one-based coordinates. Each pays at least two. A horizontal edge could occur only in another row and would force two distinct endpoints of fee at least one each. This would cost $6\cdot2+2=14>13$. Such an end therefore has no horizontal tree edge.

A centre is touched if some horizontal tree edge in the end is incident with its column. Consider the property that all six centres are present on row 6 and at most two centre columns are touched. Suppose both ends cost at most 14 and both have this property. For each centre $c$ untouched by either end, start at its top-end row-6 vertex $p$. Consider the set of tree vertices in its column that either equal $p$ or have a vertical neighbour. The set contains $p$ and excludes the centre in another column. A vertical edge cannot leave it, since its other vertex would have a vertical neighbour. Connectivity gives a horizontal exit. Its source lies outside the two ends since $c$ is untouched there. It differs from $p$, has a vertical neighbour and pays at least one. Different columns give different sources. This is [SixCuts.depart and closeA](Strip/SixCuts.lean).

| End costs | Maximum remaining | Minimum from untouched columns |
|---|---:|---:|
| Both at most 13 | $28-12-12=4$ | $6-0-0=6$ |
| 14 and at most 13 | $28-14-12=2$ | $6-2-0=4$ |
| 14 and 14 | $28-14-14=0$ | $6-2-2=2$ |

Each row is contradictory. At least one end of cost at most 14 must therefore violate the stated row-6 or touch condition in this case. This is the **first type** of exception.

中文说明。用列切口时不必假设中心列连续。起点和该列有竖邻点的树点组成一侧。竖边不能离开这一侧，所以连通性迫使一条横边离开。两端都没有接触这一列时，离开点只能在中段。各列有各自的付费点，故三种分配分别缺两份。

## 3. An end of cost 15 or 16 · 费用较高的一端

The opposite end costs at most $28-15=13$. At most $28-15-12=1$ remains for the middle. A horizontal tree edge would require two payments in its row. By the preceding low-cost lemma and [SixCuts.intersects](Strip/SixCuts.lean), every horizontal edge must be in the expensive end. Read rows inwards from this end.

For each centre column, take the part of that column outside the expensive end. It contains a tree vertex on the opposite rim, and a tree vertex of a different centre lies outside the column. A crossing edge must be vertical and must cross between rows 11 and 12. Thus both rows contain all six centres. Any extra tree site in row 12 would be horizontally adjacent to one of them. Row 12 therefore contains exactly the centres.

For each $j=2,\ldots,16$, the columns at most $j$ and those larger than $j$ contain the two outermost opposite-end centres on different sides. A tree edge must cross this cut in the expensive end. These $16-2+1=15$ cuts include the seam between columns 9 and 10. [HeavyCut.force, Shape.half and Half.masks](Strip/HeavyCut.lean) express the restrictions on each reflected half. With column one in bit zero, $2^1+2^4+2^7=146$ selects the three centres, and $\sum_{k=1}^8 2^k=510$ selects the eight cuts including the shared seam. There are $8+8-1=15$ distinct cuts. This is the **second type** of exception.

费用较高的一端必须承担全部横边。对面六个中心中的每一个都要穿过第 11、12 行之间的边界。第 12 行若多一个树点，就会与某个中心构成横边。由此得到精确的输入行。左右半块都要检查中心接缝，同一条横边可以满足两侧对接缝的要求。

## 4. What the colour search must preserve · 颜色证据

[LocalNine.palette](Strip/LocalNine.lean) produces a common assignment from the actual minimal conflict. Rename the frame colour to 0. A colour missing from the pins exists since the budget is three. If it is the frame colour take 0 as the missing colour. Otherwise a permutation fixing 0 can send it to 3. Only these two missing-colour cases are needed. At each tree site, omit that site and read the colours of its neighbours. They must be distinct and avoid the frame colour if that direction meets the frame. Opposite readings of each tree edge agree by [Label.reverse](../Strip/Label.lean). Every supported non-tree neighbour is a pin and its colour is shared among all its contacts.

Releasing a pin must make a different colour available there. Otherwise the released completion would also solve the original conflict. This alternative must avoid adjacent retained pins and the frame. Different released pins may use different completions. It is sufficient for rejection to enforce these necessary constraints for the visible pins, without asserting that local satisfiability implies a global completion. In particular a truncated window has an unrestricted external direction at an artificial side and no star condition on its last input row. [CapRectangle.exclude](Strip/CapRectangle.lean) also rules out the perimeter in rows 2 through 5 and columns 5 through 14. Its $2(10+4)-4=24$ tree sites would give a path on the other 23 sites between two neighbours of the deleted corner.

## 5. External calculation · 外部程序的覆盖范围

The [enumerator](search/enumerate.cpp) assigns each bit of a twelve-by-ten half-window in both ways, subject to the true corner, local charge and structural restrictions. In the forward traversal, setting zero-based bit $(y,x)$ with $y,x>0$ completes the neighbourhood of $(y-1,x-1)$. This accounts for each of the $11\cdot9=99$ charged sites once. The current row has a temporary lower estimate from [LocalNine.pending_le](Strip/LocalNine.lean), discarded at the row change. A reverse column traversal omits that estimate, charges the preceding row in the other order and requires equality of the **entire projected sets**. Both traversals share the local charge code. The Python program checks a retained final-row witness for every projected half-window. It also exhausts $2^{16}+2^{15}+2^{15}=131072$ assignments to smaller windows with the extra input row and column included.

Geometry checks reject an isolated tree site, a filled tree square, more opposite bends than available contacts, and the five-site branch in [RimFork.branch](../corner/Strip/RimFork.lean) on a true side. The last row is projected out after these checks. In the first type the two last-row witnesses need not agree, which can only add candidates. In the second type the last row is fixed by the mask. Both shared columns in the retained rows are matched after reflection. Swapping two equal-budget halves is redundant. Unequal budgets use the cheaper side first. Prefix colour tests use lengths 4, 6, 8, 10 and 11 with a fixed missing colour per attempt. Failure on any prefix excludes the full assignment for that missing colour.

Order the half charges $6\le a\le b$. When $a+b\le14$ either $a=6,b\le8$ or $a=b=7$. When $a+b\le16$ the possibilities are $a=6,b\le10$, $a=7,b\le9$ and $a=b=8$ as upper budgets. If the first half alone fails, there is no need to enumerate the opposite ten-unit half. The [finite checker](search/check_e2.py) records the following counts.

| Budget caps | Candidates | After colour restrictions | Outcome |
|---|---:|---:|---|
| $6+7$ | 4 pairs | Skipped | Independent control, all satisfy the low-cost property |
| $6+8$ | 64 pairs | 34 | All 34 have row-6 centres and at most two touched columns |
| $7+7$ | 285 pairs | 25 | One forbidden rectangle, all other 24 satisfy the same property |
| $6+10$ | 6 first halves | 0 | No pairing required |
| $7+9$ | 644 first halves | 16 | 234 matched pairs, zero after the full colour test |
| $8+8$ | 14,252 halves | 2,701 matched pairs before colour testing | Zero after the full colour test |

The [RUP checker](search/replay.py) replays the positive hints for every refutation. The reference CaDiCaL 2.1.2 run checked 2,079 unsatisfiable instances using 1,753,153 hints. All 574 satisfiable results passed direct model checks. Counts include shared prefixes and memoization. A timeout, invalid hint, non-unit hint or missing final contradiction fails the run. See the [recorded search](../../outputs/odd-e2-shapes-2026-12-29-r1.json) for the input plan, source digests and candidate-set digests.

**Evidence boundary.** The calculation supports $H_3(m,18)\le12m-9$ for $m\ge23$. The [kernel colour proofs](COLOUR.md) directly exclude the rejected prefixes. Completeness of the geometric search remains external. The unconditional Lean bound remains $12m-8$. If the geometric coverage is proved in Lean, only the 24 counts $12m-9$ will remain in this intermediate list, or 14 in the shorter list linked above. The two-colour requirements of [EndShapeTests.periods](Strip/EndShapeTests.lean) remain separate.

中文说明。程序的两次遍历共用逐格费用规则，不能视为两份完全独立的证明。前缀配色失败可以排除完整配色，成功只保留候选。Python 逐条回放说明输入的布尔公式不可满足。独立的 Lean 目标另从真实棋盘直接排除了表内掩码。还须证明每个真实反例都会被枚举，且两种缺色各自命中相应的禁形。现阶段不能从这次计算直接把 Lean 的 43 组写成已经只剩 24 组，更不能据此断言最小周期和起点已经通过内核。

## 6. Reproduction · 重建

Run from the repository root with Lean 4.22.0 and Python 3.10 or later. The external check also needs a C++17 compiler and CaDiCaL. Use the same solver binary for a byte-identical replay, since different builds may give different hint counts. Omit the last option to regenerate the report on stdout.

~~~sh
python3 -B formal/shapes/check_shapes.py --lean /path/to/lean
python3 -B -O formal/shapes/search/check_e2.py --cadical /path/to/cadical \
  --check outputs/odd-e2-shapes-2026-12-29-r1.json
~~~

The kernel target builds the grid dependencies and the supplementary proof terms from source and checks the transitive dependencies of the selected declarations. It does not read the search report. No separate claim of priority is made for the finite search technique or the cut argument.
