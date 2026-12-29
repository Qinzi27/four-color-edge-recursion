# Width 18 · Twenty counts for the formula, nineteen for the gap

[Lean recurrence](Strip/LongStrip.lean) · [Exact list](Strip/TwentyChecks.lean) · [Period criterion](Strip/Nineteen.lean) · [Earlier end analysis](README.md)

**Kernel result.** On odd heights the three-colour excess is nondecreasing from 49 and constant from 81. These are sufficient thresholds. The constant is one of $0,1,2$. Its value is open in Lean. The original 38 upper tests are equivalent to the exclusion of twenty individual counts at fourteen of those same heights. For the gap, nineteen of the counts together with the two-colour bounds suffice. None of the twenty individual exclusions is asserted here.

**中文结论。** 在单色固定边框、指定格至多用三色、补全使用四色的模型中，以下论证直接作用于极小不可延拓棋盘，无须另设 Geometry 前提。Lean 已证明三色极值从奇高 81 起每两行增加 24。以下 20 项和 19 项都是待证清单。精确周期及最早起点仍有明确的数学前提。

## 1. Two ways of charging a row · 两种费用

Write $p$ for the number of pins, $m$ for the height, and put $e=p+10-12m$. To refute the proposed bound a board needs $e>0$. The [corner and seam bound](../CORNER18.md) gives $e\le2$ for $m\ge23$. Thus
$$
 C=36m+2-3p=32-3e,\qquad C+2=34-3e\in\{31,28\}.
$$
Use $C$ for the original [row account](../Strip/RowLedger.lean), and $C+2$ for an upper bound on the sum of [redistributed fees](../corner/Strip/TurnFee.lean) over distinct sites. A clean row means zero **original** fee. Confusing the two accounts would invalidate the insertion and deletion arguments.

A horizontal tree edge gives two distinct paid sites in its row by [SixCuts.twoInRow](Strip/SixCuts.lean). If an interval has at most one redistributed unit, it has no such edge. On a tree site the redistributed fee dominates its original rim charge. Off the tree an unsupported site still costs two. A decrease at a supported site requires a bend centred in a neighbouring row and that bend has a horizontal arm. In the interior of the interval the neighbouring rows are present, so no decrease is possible. Dropping one guard row on each side makes the original interior sum at most one. The same argument with no units makes each interior row clean. See [FreeRows.zero](Strip/FreeRows.lean) and [LightRows.interior](Strip/LightRows.lean).

For an interval of $n$ interior rows paying at most one, assume there is no run of $L$ clean rows. With no payment, $n\le L-1$. With one payment, write the word $0^a1\,0^b$. Both $a,b\le L-1$. By [RowWindow.noOne18](../Strip/RowWindow.lean) the pattern $0001000$ is impossible, so $\min(a,b)\le2$. Consequently
$$
 n=a+1+b\le 2+1+(L-1)=L+2.
$$
This gives 10 for $L=8$ and 19 for $L=17$. The corresponding intervals forcing at least two redistributed units have lengths $10+1+2=13$ and $19+1+2=22$. [SharpMiddle.double](Strip/SharpMiddle.lean) uses the equivalent contradiction $2\cdot11\le7\cdot1+14=21$ for the first case. [LongLight.force](Strip/LongLight.lean) uses the isolated-unit bound for the second.

中文说明。付费从指定格移到转角格时可能跨行，所以区间两侧都要留一行。中间有 20 行而总费用至多一时，若两侧各有至少三个零，出现禁形。否则较短一侧至多有两个零，另一侧至少有 $20-1-2=17$ 个零。这把足够的窗口长度从 23 降到了 22。

## 2. The two ends · 端部为什么至少各付 14

Use inward indices from one at each rim. Its first eleven rows pay at least 12. If they pay at most 13, [quiet13](Strip/EndPatterns.lean) gives the six tree centres $2,5,8,11,14,17$ in row one and no horizontal tree edge in those eleven rows.

For a centre column $c$ and an inward depth $i$, take the part of this column in the first $i$ rows. It includes one tree centre and excludes another column's centre. A tree edge must cross this cut. Without horizontal edges it crosses vertically between rows $i$ and $i+1$. Applying this to all six columns forces all centres at each depth. Every other site has a horizontal neighbour among them and therefore cannot lie in the tree. This proves [QuietRows.straight](Strip/QuietRows.lean) and its [longer version](Strip/LongQuiet.lean). Three successive rows with just those centres make the middle one clean by [FreeRows.vertical](Strip/FreeRows.lean).

- In the absence of eight clean rows, an eleven-row end cannot pay at most 13. Its inner nine rows would be clean. Both ends therefore pay at least 14.
- In the absence of seventeen clean rows, take nineteen rows at each end. If the first eleven already pay 14, the claim follows. Otherwise a horizontal edge must occur in rows 12 through 19, since without one the centres continue and rows 2 through 18 are clean. The two additional sites in the row of this edge are outside the first eleven and give at least $12+2=14$.

Each count uses distinct actual grid sites. When one site in a middle interval already pays two, it is listed just once. See [MiddleCharge](Strip/MiddleCharge.lean) and [LongCharge](Strip/LongCharge.lean).

## 3. Insertion and deletion · 增删两行

| Assumption on a violating board | Available rows | Forced redistributed fee | Available fee |
|---|---:|---:|---:|
| No clean run of eight, $e=2$ | $11+10+11=32$ | $14+1+14=29$ | 28 |
| No clean run of eight, $e\ge1$ | $11+13+13+11=48$ | $14+2+2+14=32$ | at most 31 |
| No clean run of seventeen, $e\ge1$ | $19+22+22+19=82$ | $14+2+2+14=32$ | at most 31 |

The first middle interval requires just one unit because ten zero-fee rows in the redistributed account give eight clean interior rows. For heights above the displayed sums, unused middle rows can be omitted because fees are nonnegative.

[LongStrip.grow](Strip/LongStrip.lean) uses [TurnEdit](../Strip/TurnEdit.lean) to insert two rows and 24 pins at height at least 48 on a violating board. The excess is unchanged because $24-12\cdot2=0$. If the optimum is already the proposed lower bound, the next lower board gives the same one-sided inequality. Hence $H_3(m+2)\ge H_3(m)+24$ at every odd $m\ge49$.

For odd $m\ge81$, the next height $m+2\ge83$ exceeds the deletion threshold. If the next optimum is above the lower bound, [shrink](Strip/LongStrip.lean) replaces fifteen rows by thirteen, with each release preserved by the [contraction proof](../CONTRACTION18.md). The new count is smaller by 24. Otherwise the lower board at $m$ already suffices for the reverse inequality. Altogether
$$
 H_3(m+2,18)=H_3(m,18)+24\quad (m\ge81,\ m\ \text{odd}).
$$

算式 $19+22+22+19=82$ 作用在待删的较高板上。取奇数 $m=81$，待删板高为 83，所以递推从 81 起成立。未证明这是最早起点。每两行的增量相同，不能据此确定截距。

## 4. Exact list · 完整的高度与指定格数

| Count to exclude | Early odd heights | Late height | Total |
|---|---|---:|---:|
| $12m-8$ | 23, 25, 27, 29, 31 | 81 | 6 |
| $12m-9$ | 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47 | 81 | 14 |

At 81 the two counts are $12\cdot81-9=963$ and $12\cdot81-8=964$. Begin with the upper count alone. If its exclusion fails at $m$ and holds at $m+2$, insertion would be contradictory. The first row of the table in section 3 forces $m<32$. The late test and the recurrence cover all odd heights at least 81. Descending by two gives [six_iff](Strip/TwentyChecks.lean). Once the upper count is excluded, apply the same reasoning with the second row of section 3 to the lower count. This leaves $m<48$. The reverse direction follows since any board at either count violates the proposed bound.

原清单含 $38\cdot6=228$ 组。[统一上界](../ends/Strip/FortyThree.lean)直接排除 $38\cdot4=152$ 组。剩下 $76$ 组中，$56$ 组由其余 $20$ 组通过后推出。全部 20 组涉及 14 个不同高度，均在原清单中。这里的 $56$ 组不能提前算成无条件排除。[original](Strip/TwentyChecks.lean) 证明两份清单整体等价。[shapes](Strip/TwentyChecks.lean) 将上档六组与相应端部例外证据相连。[外部计算](README.md)支持排除上档。[颜色证明](COLOUR.md)已在内核排除表内各项，尚欠枚举覆盖。

## 5. Why nineteen suffice for the gap · 为什么可以省一项

Omit only $(23,267)$. By [TwentyChecks.tail](Strip/TwentyChecks.lean) the remaining nineteen checks are equivalent to $H_3(23)\le267$ and $H_3(m)=12m-10$ at all odd $m\ge25$. Assume also the two-colour bounds [AnchorMove.Second](../Strip/AnchorMove.lean). These give $H_2(m)=34\lfloor m/3\rfloor+2+2[m\bmod3=2]$ on the same tail. Put $\Delta=H_3-H_2$ and $R=3\Delta-2m$. Then
$$
 \Delta(m+6)-\Delta(m)=72-68=4,\qquad R(m+6)-R(m)=3\cdot4-12=0.
$$
At the exceptional step use only $H_3(29)\ge338$, $H_2(29)=310$, $H_2(23)\ge244$ and $H_3(23)\le267$. They give
$$
 \Delta(29)-\Delta(23)\ge(338-310)-(267-244)=28-23=5>4.
$$
Thus $R(23)$ differs from $R(29)$ and hence from $R(23+6k)$ for every $k\ge1$. A positive even period $t$ must satisfy $3\mid2t$ by integrality, so $6\mid t$. Every odd start at or below 23 therefore fails. Conversely every multiple of six works from every odd start at least 25.

[Nineteen.profile](Strip/Nineteen.lean) proves this implication. Its two-colour premise can be supplied by the two local hypotheses and the 117 separate checks in [PackOptimal](../witness/PackOptimal.lean). Those inputs are still open. [Nineteen.transfer and criterion](Strip/Nineteen.lean) also give an alternative without either formula. Test the 28 six-row gap increments at $25,27,\ldots,79$, the exceptional step at 23 and the two-colour increments of 68 from 81 in the two nonzero classes modulo three. The multiple-of-three class already follows from [Eighteen.exactMultiples](../Strip/Eighteen.lean).

中文说明。周期路线的 19 组是上档 6 组加下档 13 组，与旧版的 19 组上档检验含义不同。去掉 $(23,267)$ 后仍须排除 $(23,268)$。若允许 268，上述差的下界会降为 $28-(268-244)=4$，不足以证明最早起点。只求余项时，奇高 $m\ge81$ 的三色线性项可以消去。于是差值的偶周期集合与 $3H_2-34m$ 的偶周期集合相同。这个等价关系本身无条件成立。

## Reproduction · 复算

From the repository root run the following commands. The [arithmetic checker](../witness/middle.py) enumerates words of total cost zero or one and tries end budgets separately. The Lean target builds its own proof terms and does not import the arithmetic output or an external search result.

~~~sh
python3 -B -O formal/witness/middle.py --json
python3 -B formal/shapes/check_shapes.py --lean /path/to/lean
~~~

The recurrence and criteria are covered by the [supplementary build](../../outputs/odd-formal-shapes-2026-12-29-r2.json). Each claimed implication keeps its mathematical inputs explicit.
