# Two excluded counts at each of 38 heights · 每个高度排除两档

[Exact grid predicate](Strip/BoardCheck.lean) · [Height reduction](ANCHOR_TESTS18.md) · [Contraction](CONTRACTION18.md) · [Remaining statements](rim/Strip/SixtySix.lean) · [Period transfer](track/Strip/TailGap.lean)

This file records the intermediate bounds. See [the stronger corner argument](CORNER18.md) for the current 43 three-colour pairs and the conditional 117 two-colour pairs. Section 5 below remains independent of these counts.

下文第 1 至 4 节保留中间结果。新的角部证明又排除了两档。第 5 节直接处理差值，不需先验证两个闭式。

## Scope · 适用范围

At width 18 the fixed frame has a single colour. Pins use at most $j$ colours. A completion can use all four. Count pins in an inclusion-minimal nonextendible board and maximize over such boards.

* [NoFive.upper](rim/Strip/NoFive.lean) proves $H_j(m,18)+6\le12m$ for every $j>0$ and $m\ge20$, with no parity condition.
* [SixtySix.top38](rim/Strip/SixtySix.lean) proves all 38 inclusive intervals $[12m-5,12m-4]$ empty for $j=3$. This is 76 individual exclusions. [SixtySix.compact](rim/Strip/SixtySix.lean) leaves **66 pairs at 24 heights**, logically equivalent to the three-colour formula for all odd $m\ge23$.
* [TailGap.transfer](track/Strip/TailGap.lean) equates the sets of even periods for two residuals on any tail starting at or after 121. The eventual three-colour constant need not be known. The sharp period and onset are still conditional.

原清单每个高度原有六档，已证明最上两档不可能。每个高度还剩四档，所以在这一步没有一个原高度的完整六档区间能在这里标记为全部通过。后续的等价归约又把需要直接排除的组合缩减到 66 组。等价式不预设这些区间为空。

## 1. Charges on the actual grid · 从真实网格计费

Use [Incidence.layout](Strip/Incidence.lean) for a board with $p>2$ pins. Write $T$ for its critical tree, $P$ for the pins, $F$ for the free cells and $U=F\setminus T$. A rim cell lies in the rectangle and touches the outside frame. Write $b(S)$ for the number of rim cells in $S$. If a pin has $k_z$ tree neighbours, it contributes $k_z-1$ duplicate contacts. Each pin touches the tree. [RowLedger.identity](Strip/RowLedger.lean) and [Incidence.boundary](Strip/Incidence.lean) give

$$
\begin{aligned}
C &=36m+2-3p=b(T)+\sum_{z\in P}(k_z-1)+2|U|,\\
C &\ge b(F)+\sum_{z\in P}(k_z-1)+|U|.
\end{aligned}
$$

The inequality uses $b(F)-b(T)\le |U|$. At $p\le2$ the claimed upper bound holds immediately. To exclude larger counts it suffices to consider $C\le17$. Then $3p\ge36m+2-17=36m-15$, so $p\ge12m-5\ge235>72$.

For $x\in T$ let $d_x$ and $h_x$ be its vertical and horizontal degrees. Write $A$ for the number of right angles counted with multiplicity. Each of the $d_xh_x$ choices at $x$ has an opposite pin. The square cannot close within the tree. The two arms already meet at $x$. The pin estimate in [Angles](Strip/Angles.lean) and double counting in [AngleLower](track/Strip/AngleLower.lean) prove

$$
\sum_{z\in P}(k_z-1)\ \ge\ A=\sum_{x\in T}d_xh_x.
$$

Thus repeated use of a pin is covered by its actual charge. Define $s_x=2-h_x,0,h_x$ respectively when $d_x=0,1,2$. The following identity has three checks. For $d_x=0$ both sides equal 2. For $d_x=1$ both equal $2+h_x$. For $d_x=2$ both equal $2+2h_x$.

$$
d_x+h_x+[d_x=1]+s_x=2+d_xh_x.
$$

Sum over the tree and substitute $\sum_x(d_x+h_x)=2|T|-2$. With $D$ the number of cells having $d_x=1$ this gives $A+2=D+\sum_x s_x$.

## 2. Why six centres suffice · 六个中心如何给出下界

Use one-based column numbers $2,5,8,11,14,17$. Suppose all six centres on a row $y$ belong to the tree. Let $r$ be the number of tree sites in the row. The six disjoint triples partition the row, hence the sum of horizontal degrees at the six centres is exactly $r-6$ by [EndExtra.exactRow](rim/Strip/EndExtra.lean).

Let $k$ centres have vertical degree zero. Each of the other $6-k$ columns contains a vertical edge. In each such column the upper end of the first edge and the lower end of the last edge have vertical degree one. They are distinct even for just one edge. Different columns give different sites by [VerticalEnds.countColumns](track/Strip/VerticalEnds.lean). Consequently $D\ge2(6-k)$. The $k$ remaining centres contribute at least $2k-(r-6)$ to the surplus. Other contributions are nonnegative. Therefore

$$
A+2\ \ge\ 2(6-k)+2k-(r-6)=18-r,\qquad A+r\ge16.
$$

This is [EndAngles.bound](rim/Strip/EndAngles.lean). If $y$ is a boundary row, the two opposite corners require two additional free rim sites. Each corner is itself free or touches a tree site on the rim. Their possible columns are disjoint, and neither site can lie in row $y$. Thus $b(F)\ge r+2$ and $C\ge A+b(F)\ge18$.

中文说明。即使六个中心没有全部接上竖边，缺失的竖边也有补偿。设缺失 $k$ 个，竖向端点下界少了 $2k$，但这 $k$ 个点的局部余量可补回至少 $2k-(r-6)$。剩下的 $r-6$ 由同一行六中心以外的树点支付。每个非中心只邻接本组三元组的中心，不会被两次使用。

## 3. Forcing a boundary row · 低费用端的有限证明

The two sets of ten rows are disjoint for $m\ge20$. If $C\le17$, one has cost at most 8 since $9+9=18$. Split its width into two halves of nine columns each. The corner bounds give at least 3 on each half. The two bills are therefore bounded componentwise by one of $(3,5),(4,4),(5,3)$. For example, if neither side is at most 3 then both are at least 4 and the total forces $(4,4)$.

The local predicate [RimTen.Sharp](rim/Strip/RimTen.lean) uses ten rows and an open eleventh row. For a cell, two flags record charge at least one and at least two. In a sum of flags, selection of a two-unit cell consumes both units at once. Thus a cap on the flags follows from the actual bill even at a cell charged more than two. The relaxation uses these facts.

1. Off-board positions are absent. The two corners cannot belong to the tree. An occupied site on the rim pays at least one unit.
2. No full tree square is possible. A cell with no tree neighbour pays two. A non-tree cell with at least two or at least three tree neighbours pays at least one or two units respectively.
3. In inward rows 2, 5 and 8, if a horizontal tree edge occurs then that row contains a right angle. [RimTenGrid](rim/Strip/RimTenGrid.lean) obtains the implication on the actual board from the angle of an edge. No row beyond the open cut is assumed clean.

[The local kernel proof](rim/Strip/RimTenKernel.lean) forces all six centres on the first row under these conditions. [RimTen.edge](rim/Strip/RimTenGrid.lean) chooses the end and transfers the result to $T$. Section 2 now contradicts $C\le17$. Since $C=36m+2-3p\equiv2\bmod 3$, the first possible charge at least 18 is 20. Hence $3p\le36m+2-20=36m-18$, giving $p\le12m-6$.

中文说明。外框向内的前十行与后十行互不相交。总费若至多 17，至少一端至多 8。两半各付至少 3，因此只需覆盖上面的三种预算。有限命题保留第十一行作为开放接口，由实际费用推出其前提。再把六中心代入第 2 节，得到至少 18，矛盾。利用模三限制把 18 提到 20，便在每个高度同时排除了 $12m-5$ 和 $12m-4$。

The independent, weaker [NoFour.upper](track/Strip/NoFour.lean) uses a clean band and a [five-unit rim estimate](track/Strip/RimFive.lean). It gives $p\le12m-5$ and [69 pairs](track/Strip/Remaining.lean) before the ten-row argument. The stronger proof only uses the common local angle and endpoint machinery.

## 4. Precisely what remains · 剩余清单

The original [38 tests](Strip/AnchorCheck.lean) now require at most $38\cdot4=152$ pairs. In the [24-height reduction](extra/Strip/FinalAnchor.lean), the interval is $[12m-9,12m-10+w]$ with

$$
w=\begin{cases}
4 &m=121,\\
\min\{4,\lfloor(158-2m)/21\rfloor\} &m=23,25,\ldots,67.
\end{cases}
$$

The earlier bound applies to the last possible failure below a passing height. Each extra level $e=1,2,3,4$ can occur only up to $m\le(158-21e)/2$. Rounding down to an odd height gives $67,57,47,37$, respectively. Starting at 23, the numbers of eligible heights are $(67-23)/2+1=23$, $18$, $13$, $8$. Hence $23+18+13+8=62$. The last test has $12\cdot121=1452$ and counts $1443,1444,1445,1446$, giving $62+4=66$. Relative to the 70-pair table, delete $(23,271),(25,295),(121,1447),(121,1448)$.

三色每组仍可能对应极多棋盘。对每组都要排除真正的极小不可延拓棋盘，不能从程序打印的状态个数推出结论。二色另有 [TwoSmall](witness/TwoSmall.lean) 的 15 项条件归约。若能从棋盘推出 Reclose 和 Pack，并通过二色 119 组与三色 66 组，就可以应用 [SixtySix.periods](rim/Strip/SixtySix.lean)。现阶段这是一个条件定理。

## 5. A route using only the difference · 只处理差值的另一条路线

Write $D(m)=H_3(m,18)-H_2(m,18)$, $R(m)=3D(m)-2m$, $S(m)=3H_2(m,18)-34m$. For every odd $m\ge121$ and even $t\ge0$, iterate [FinalAnchor.stable](extra/Strip/FinalAnchor.lean) exactly $t/2$ times. The gain in $H_3$ is $24(t/2)=12t$. It follows that

$$
R(m+t)-R(m)=36t-3\bigl(H_2(m+t,18)-H_2(m,18)\bigr)-2t
=-\bigl(S(m+t)-S(m)\bigr).
$$

Thus every even shift works for both residuals or for neither on the same tail beginning at $B\ge121$. At $t=6$ equality requires $H_2(m+6,18)=H_2(m,18)+68$. For $m\equiv3\bmod6$ this already follows from [Eighteen.exactMultiples](Strip/Eighteen.lean) since the quotient increases by two. In particular $D(m+6)-D(m)=72-68=4$ there.

[TailGap.classification](track/Strip/TailGap.lean) proves that the full classification of periods and onsets is equivalent to the conjunction below, without assuming any closed form.

* For the $(119-25)/2+1=48$ odd starts $25,27,\ldots,119$, verify $D(m+6)=D(m)+4$.
* From 121 on, for residues 1 and 5 only, verify the two-colour increment of 68. The bounded version uses the normalized score $3H_2-34m+56$ below the [explicit start plus period](Strip/Residues.lean). Equality for the rest follows by taking the matching residue in the preceding full period. The bound is far too large for a direct loop.
* Verify $D(29)\ne D(23)+4$. The [endpoint criterion](Strip/Endpoint.lean) combines this single failure with the recurrence. Every positive even period must be a multiple of six by integrality. A multiple of six applied at 23 lands in the progression starting at 29, so postponing the shift cannot repair this failure.

中文说明。余项 $R$ 和 $S$ 的增量互为相反数，三色公式的常数项自动消去。由此只需处理前段 48 个六步差、尾段两种二色余类，以及从 23 到 29 的一次例外。这里的“只需”是必要且充分的数学归约。该合取尚未验真，121 也只是便于证明的充分界。

## 6. Reproduction and attribution · 复核与归属

Run each supplementary target separately with Lean 4.22.0. The kernel proof of a local propositional statement can require around a gigabyte of compiled data. Neither build takes an external board table as an assumption.

~~~sh
python3 -B formal/track/check_track.py --lean /path/to/lean
python3 -B formal/rim/check_rim.py --lean /path/to/lean
~~~

[Goto and Kobayashi, Theorem 1.1](https://arxiv.org/pdf/2109.14108) already gives connected domination number $6m+6$ on this rectangle. Attach each pin to $T$ with one edge. Each remaining free component can be spanned and attached to one pin, losing at most one leaf and gaining at least one. The non-leaves of the resulting spanning tree form a connected dominating set. Thus the numerical upper bound also follows externally from $p\le18m-(6m+6)$. Counting bends has precedents in [Srinivasan and Narayanaswamy, Lemmas 9 and 10](https://arxiv.org/pdf/2011.11328). The Lean argument above proves its grid estimate directly. No priority is claimed for the numerical bound or the counting technique.
