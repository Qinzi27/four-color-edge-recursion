# Width 18, four counts excluded at each of 38 heights · 十八列角部上界

[Boolean grid test](Strip/BoardCheck.lean) · [Initial lists](ANCHOR_TESTS18.md) · [Tree identities and the gap](TRACK18.md) · [Final statements](ends/Strip/FortyThree.lean)

The monochromatic frame is fixed. A minimal conflict has no four-colour completion and every single-pin release permits one. Let $H_j$ be the largest pin count of such a conflict with at most $j$ pin colours. The first two bounds include even heights.

| Lean theorem | Conclusion | Scope |
|---|---|---|
| [NoSix.upper](corner/Strip/NoSix.lean) | $H_j\le12m-7$ | $m\ge16$, $j>0$ |
| [NoSeven.upper](ends/Strip/NoSeven.lean) | $H_j\le12m-8$ | $m\ge23$, $j>0$ |
| [FortyThree.top38](ends/Strip/FortyThree.lean) | $[12m-7,12m-4]$ is empty | All 38 original heights, $j=3$ |
| [FortyThree.compact](ends/Strip/FortyThree.lean) | The 43 exclusions below are equivalent to the full three-colour formula | Equivalence proved, tests open |

已知下界给出奇数 $m\ge23$ 时 $12m-10\le H_3\le12m-8$。原清单的 38 个高度各有六档。上面四档均已从棋盘定义排除，共 $38\cdot4=152$ 组。每个高度还剩两档，完整六档通过的高度数仍为零。利用增删行可以把需要直接证明的 $38\cdot2=76$ 组进一步减至 43 组。

## 1. Moving the angle charge · 把转角费移到树点

Write $p$ for the pin count. If $p\le4$ both bounds follow immediately. Otherwise take the critical tree $T$, pins $P$ and free sites outside the tree $U$ from [Incidence](Strip/Incidence.lean). Write $b(T)$ for the number of rim sites in $T$. A pin $z$ sees $k_z\ge1$ tree sites. The cost is

$$
C=36m+2-3p=b(T)+\sum_{z\in P}(k_z-1)+2|U|.
$$

At a tree site let $d,h$ count vertical and horizontal tree neighbours. Take $s=2-h,0,h$ when $d=0,1,2$ respectively. Then $d+h+[d=1]+s=2+dh$. In the three cases both sides equal $2,2+h,2+2h$. Using the degree sum $2|T|-2$ gives $\sum_T([d=1]+s)=2+\sum_T dh$.
Every right angle has an opposite pin and the number $a_z$ of angles opposite a pin is at most $k_z-1$ by [Angles](Strip/Angles.lean). The two counts of angles agree by [AngleLower](track/Strip/AngleLower.lean).

| Site | Full charge | Lower estimate used in a corner |
|---|---|---|
| Tree | $[\mathrm{rim}]+[d=1]+s$ | $[\mathrm{rim}]+[d=1\ \lor\ h=1]$ |
| Pin | $k_z-1-a_z$ | One for just two opposite contacts, zero otherwise |
| Free outside the tree | 2 | 2 |

The tree estimate follows from the three cases for $d$. Two opposite contacts alone cannot support a perpendicular pair. A free site outside $T$ has no tree neighbour by closure. [TurnFee.sharpBound and bound](corner/Strip/TurnFee.lean) prove both estimates on any list of distinct board sites with budget $C+2$.

把每个指定格 $z$ 支付的 $a_z$ 转角费移走，树点合计收到 $\sum_z a_z+2$，净增加恰为 2。树点有一条竖邻边或者一条横邻边时，弱估计只加一份，即使两种情形同时发生也不重复收费。不同角盒相加前要证实互不相交。

## 2. A forbidden branch · 边框旁的禁形

Use one-based coordinates from a corner, first inward and then along the edge. Suppose row 1 at positions 3 through 7 lies outside $T$ and row 2 there lies in $T$. Then $(3,5)$ cannot be in $T$ by [RimFork.branch](corner/Strip/RimFork.lean).

1. All five outer sites are pins since each touches the tree. Assume $(3,5)$ belongs to the tree. The sites $(3,4)$ and $(3,6)$ touch the tree and cannot be in it, since each would close a square. Both are pins.
2. Write $z$ for the colour at $(1,5)$. In a triple of consecutive rim pins the two outer colours agree. Otherwise the frame and the two neighbours would exclude three different colours at the middle, forcing its original colour even after release. This would complete the original conflict. Apply this to the triples centred at 4 and 6.
3. For $i=4,6$ omit $(2,i)$ in a critical-tree colouring. The four neighbours must have distinct colours, since a missing colour could be put back. Its two horizontal neighbours avoid $z$ by the pins directly above them. The pin at $(1,i)$ also avoids $z$. Only the pin at $(3,i)$ can supply $z$.
4. Omit $(3,5)$. Two distinct neighbours have fixed colour $z$, a contradiction.

[Both orientations](corner/Strip/RimFork.lean) and [the horizontal shift to positions 6 through 10](ends/Strip/RimMore.lean) use the same argument. 释放边框上的中间指定得到两旁同色。临界树删点时，四邻必须分别用尽四色，于是两枚内侧指定都被迫等于外侧中心的颜色。两次删点的补全可以不同，传递的只有原棋盘上固定的指定色。第三次删点时这两个同色邻点迫使矛盾。

## 3. The finite windows · 角盒及接缝

Let $x$ record tree membership. Flags $a,b$ indicate that the weak fee is at least one and at least two. Taking a two-unit payment consumes the site once and lowers the target by two. A site with no tree neighbour must have $b$ since a nontrivial connected tree has no isolated point. A tree site without the turn payment must have matching up/down and left/right bits. A tree site on the rim also pays the rim unit. The opposite-contact rule and branch bans complete the local conditions. The outer frame has no tree points. At an artificial cut the neighbouring bits are left free.

[SixCorner.sharp](corner/Strip/SixCornerKernel.lean) checks that an $8\times8$ corner costs at least six. [SixCornerGrid](corner/Strip/SixCornerGrid.lean) instantiates it at the four corners. For $m\ge16$, $2\cdot8\le m$ and $2\cdot8\le18$, hence $C+2\ge4\cdot6=24$. As $C\equiv2\bmod3$, $C\ge22$ implies $C\ge23$. Then $3p\le36m+2-23=36m-21$, proving $p\le12m-7$.

For the next count suppose $m\ge23$ and $C\le23$. Each end consists of eleven rows, divided into two nine-column halves. These four halves are disjoint. Each contains an eight-by-eight corner, so both ends cost at least 12 each and at most $25-12=13$ each. At either end choose a half of cost at most 6. Its opposite half costs at most 7.

A standard half-row has tree sites exactly at positions 2, 5 and 8. An empty seam means no tree site at either of positions 9 and 10 on rows 1, 2 and 3. Position 10 is the first across the cut. The [local statements](ends/Strip/SevenCorner.lean) have [three kernel proofs](ends/Strip/SevenCornerKernel.lean).

* **Low.** In the eleven-row half of cost at most 6, add the shifted ban. Either $(x_{1,9},x_{1,10})=(0,1)$, or the first two half-rows are standard and the seam is empty.
* **Edge.** In the first eight rows of the other half, cost at most 7 forces $x_{1,9}=1\Rightarrow x_{1,10}=1$. Reflection exchanges columns 9 and 10. The exceptional pair would be $(1,0)$ there, which is impossible.
* **Align.** Under the same cost cap, the reflected empty seam forces the first two opposite half-rows to be standard as well.

[SevenCornerGrid.atEnd](ends/Strip/SevenCornerGrid.lean) justifies the reflection, fee restriction and actual seam on the grid. At both ends the first two rows have exactly the six tree sites in columns $2,5,8,11,14,17$.

两端各至少 $6+6=12$，总额至多 $23+2=25$。因此任一端至多 13，每端两半中必有一半至多 6，另一半至多 7。左半第 10 列在右半坐标下是第 9 列。反射时两侧共享的是真实格点。低费半端唯一的例外被另一侧的蕴含排除，前三行空接缝再强制另一半对齐。

## 4. Two missing units · 横向端点的两份费用

Each of the twelve centres in the top and bottom rows has $d=1,h=0$ and pays two, for a total of 24. A connected tree meeting columns 2 and 5 must contain a horizontal edge. On a row containing one take the leftmost starting site and rightmost ending site of horizontal edges. These sites are distinct even if the row has just one edge. Each has $h=1$ and pays at least one. Neither can be on the two outer rows. Thus $C+2\ge24+2=26$, contradicting $C\le23$.

[EndStraight.centres](ends/Strip/EndStraight.lean) works even with extra rim tree sites. Each centre with a horizontal neighbour uses a distinct flank within its triple for the second unit. Each remaining centre has $h=0$ and pays the second unit itself. On a rim row $d\le1$, so the full fee covers $1+[h=0]+[h=1]$. This reserves the endpoint payment even on that row.

Since $C>23$ and $C\equiv2\bmod3$, $C\ge26$. Consequently $3p\le36m+2-26=36m-24$ and $p\le12m-8$. 横向计数先得到的是 $C+2\ge26$，即 $C\ge24$。只有再用 $C=36m+2-3p\equiv2\pmod3$ 排除 24 和 25，才得到 $C\ge26$。

## 5. Remaining three-colour inputs · 三色待证项

For $p=12m-10+e$ one has $C=32-3e$. The upper bound implies $3e\le6$, leaving only $e=1,2$. [NoSeven.truncate](ends/Strip/NoSeven.lean) shortens an arbitrary upper interval via the specification of the Boolean checker. [FortyThree.iff38 and compact](ends/Strip/FortyThree.lean) combine this with the [last-failure argument](ANCHOR_TESTS18.md) and [two-row contraction](CONTRACTION18.md). For an early last failure $2m+21e\le158$. Thus $e=1$ requires $m\le68.5$ and $e=2$ requires $m\le58$. Taking odd heights yields 67 and 57.

| Odd heights | Remaining counts, inclusive | Number |
|---|---|---:|
| $23,25,\ldots,57$ | $12m-9,12m-8$ | $((57-23)/2+1)\cdot2=36$ |
| $59,61,\ldots,67$ | $12m-9$ | $(67-59)/2+1=5$ |
| $121$ | $1443,1444$ | 2 |
| **Total** | | **43** |

Height 121 has no assumed passing successor, so it retains both counts. The whole conjunction is equivalent to all 38 tests. An omitted height has no individual pass recorded by that omission. 末项若通过，才可从高到低使用提前超界的约束。上表中的 43 组按高度和指定格数计数，每组仍可能包含极多候选棋盘。

## 6. Two colours and the onset · 二色与起点

[PackOptimal](witness/PackOptimal.lean) optimizes the use of the **assumed** [TwoSmall.Pack](witness/TwoSmall.lean) inequalities. For $m\ge31$ write $n=m-10=9q+r$, $0\le r<9$. Take $a,b,c$ disjoint windows of lengths $5,7,9$. Set $k=a+b+c$, $\ell=5a+7b+9c\le n$ and $w=3a+5b+7c=\ell-2k$. Then

$$
\max w=7q+(0,0,0,1,1,3,3,5,5)_r .
$$

If $k\le q$, then $w\le7k\le7q$. If $k=q+1$, then $w\le7q+r-2$ and $w-7q=7-4a-2b$ is odd. The greatest allowable odd increase is at most $-3,-1,-1,1,1,3,3,5,5$ respectively. If $k\ge q+2$, then $w\le7q+r-4$, which never beats the displayed maximum. Take $q$ nines when $r=0,1,2$. When $r=3,4$ replace one nine by seven and five, increasing the length by $12-9=3$ and the payment by $5+3-7=1$. Otherwise append five or seven as space permits.

The ceiling is $\lfloor(34m+6-\max w)/3\rfloor$ under the induction hypotheses, with zero debit below 31. At $m=49$ the payment increases from 28 to 29, reducing $\lfloor(1672-28)/3\rfloor=548$ to $\lfloor1643/3\rfloor=547$. At $m=59$ it increases from 35 to 36, reducing $\lfloor(2012-35)/3\rfloor=659$ to $\lfloor1976/3\rfloor=658$. These are the only changes to the 15-height list, leaving $119-2=117$ pairs.

[FortyThree.periods](ends/Strip/FortyThree.lean) requires Reclose, Pack, the 117 exclusions and the 43 exclusions. A [second criterion](TRACK18.md) instead uses increments of the gap and two-colour optimum. Neither route here establishes the least period or the earliest start unconditionally.

二色的最优装填只证明怎样充分使用假设给出的三种不等式。还要从真实棋盘证明端部重接与窗口收费，并核验二色 117 组及三色 43 组，才能沿这条路线得到最小正偶周期 6、最早奇起点 25。三色从 121 起两行增量恒为 24 已无条件成立，常数超额仍可能为 0、1 或 2。

## 7. Reproduction and prior work · 复核和文献边界

Run the arithmetic check from the repository root. The second command makes a fresh build with Lean 4.22.0 and checks the proof terms and their axiom dependencies, including the two-end argument. Large temporary compiled modules can exceed one GiB each.

~~~sh
python3 -B -O formal/witness/upper_pairs.py --json
python3 -B formal/corner/check_corner.py --ends --lean /path/to/lean
~~~

The [connected domination result](https://arxiv.org/pdf/2109.14108) already gives $12m-6$ in the range $m\ge23$ by the [spanning tree argument](TRACK18.md). [Counting bends](https://arxiv.org/pdf/2011.11328) also has precedents. The improvements here use the fixed frame, the common colour of repeated contacts with a pin, and release of each pin. No priority claim is made.
