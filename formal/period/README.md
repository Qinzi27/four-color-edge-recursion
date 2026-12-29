# 十八列的最小最终周期 / Least eventual period at width eighteen

[Lean 主定理](Strip/Verified18.lean) · [内核审计](../../outputs/odd-formal-period18-2026-12-29-r2.json) · [独立整板实验](whole/README.md) · [整板回放摘要](../../outputs/odd-18-whole-2026-12-29-r1.json)

**已证。** 对奇数行高，余项的最小正偶周期是 **6 行**。有唯一最早奇起点 $B$，满足 $17\le B\le61$。$B=25$ 的判据见第 4 节。**尚未在 Lean 中证明判据成立。**

**Proved in Lean.** The least eventual shift is six rows, or three odd-height sample intervals. All admissible starts and shifts satisfy exactly $B'\ge B$ and $6\mid t$ for a least odd $B$ between 17 and 61. The equality $B=25$ remains open in the kernel. The independent whole-board experiments supply no premise to these theorems.

沿用[格图定义](../../docs/FORMAL-2026-12-28.md)。整个矩形外围是同一固定色。指定格至多用 $j$ 种颜色，补全允许用四色。一个冲突不可补全，释放任一指定格后都可以补全。记其指定格数最大值为 $H_j(m)=H_j(m,18)$。框不计数。令

$$
\Delta(m)=H_3(m)-H_2(m),\qquad R(m)=3\Delta(m)-2m .
$$

整数差在 Lean 中用 `Int`。周期指 $R$ 的周期，$\Delta$ 本身每六行增加 4。只比较正偶数位移。最早起点在奇数 $B\ge3$ 中取最小值。

| Lean | 无条件结论 / Unconditional theorem |
|---|---|
| [Covered.bound](Strip/Covered.lean) | $H_3(m)+9\le12m$，所有 $m\ge23$，包括偶高 |
| [Period18.two](Strip/Period18.lean) | $H_2(m+6)=H_2(m)+68$，奇高 $m\ge79$ |
| [LongStrip.stable](../shapes/Strip/LongStrip.lean) | $H_3(m+2)=H_3(m)+24$，奇高 $m\ge81$ |
| [Period18.step, least, onset](Strip/Period18.lean) | $\Delta(m+6)=\Delta(m)+4$ 从奇高 81 起成立，所有最终正偶周期恰为 6 的正倍数，最早奇起点属于 $[17,81]$ |
| [Start18.iff19](Strip/Start18.lean) | 直接以 19 个差值比较判定 $B=25$，无需给出两个极值的常数项 |
| [Verified18.results](Strip/Verified18.lean) | 三色精确公式覆盖每个奇高 $m\ge23$，38 项全部成立，二色与差值从奇高 61 起递推，最早奇起点属于 $[17,61]$，判定 25 只需 9 次二色比较 |

## 1　消去几何覆盖前提 / Discharging the geometry

设真实棋盘有 $p\ge12m-8$ 个指定格。账本给出 $C=36m+2-3p\le36m+2-3(12m-8)=26$。临界树的逐格加强费用总和为 $C+2\le28$。取一端 11 行的 18 列，按左右各 9 列分块。第 12 行提供邻格。各块费用至少 6。横向反射把较便宜的一块放左侧，反射同时作用于树、颜色和边标签。

[EndPatterns.alternatives](../shapes/Strip/EndPatterns.lean) 从棋盘推出三个分支。费用至多 13 而违反静止条件的分支被 `quiet13` 排除。剩下两种形状在 [MaskWindow](Strip/MaskWindow.lean) 中逐格定义。按 1 起算，中心列是 $2,5,8,11,14,17$。

* A 的第 6 行缺少一个中心，或至少三个中心列在前 11 行内参加水平树边。总费至多 14，左右有序，所以左块为 6 时右块至多 8，左块为 7 时右块至多 7。
* B 的第 11 行包含全部中心，第 12 行恰为中心。第 2 至 16 列后的每个切口在前 11 行内都被跨越。总费至多 16，所以对应上界是 $(6,10),(7,9),(8,8)$。

[MaskProject](Strip/MaskProject.lean) 与 [PaletteRead](Strip/PaletteRead.lean) 使用同一张占用图。真实棋盘给出每个水平及竖直树边的共享标签、接触固定点的颜色、边框约束和释放所需的替换颜色。归一化后框为 0，缺色取 0 或 3。[MaskUpper](Strip/MaskUpper.lean) 将这五个矛盾接回原始棋盘。[Covered.upper](Strip/Covered.lean) 已提供全部五项证明，无需任何几何枚举表的完备性。

Each case couples the geometric and colour constraints in a single assignment. [WindowProof](Strip/WindowProof.lean) requests propagation hints and reconstructs proof terms with [PropTrace](../Strip/PropTrace.lean). The kernel checks the terms. The older list of 2,079 prefix exclusions and its external mask search are unnecessary for this inference.

| 形状和上界 | 原子数 | 初始子句数 |
|---|---:|---:|
| A 6+8 | 5,832 | 39,033 |
| A 7+7 | 5,832 | 39,033 |
| B 6+10 | 6,059 | 39,911 |
| B 7+9 | 6,059 | 39,911 |
| B 8+8 | 6,059 | 39,911 |

[Inspect.lean](Inspect.lean) 另行逐条检查 $2\cdot39033+3\cdot39911=197799$ 条初始子句的证明类型。生成器枚举 $2^9$ 个邻域及两种边界标志，检查 $512\cdot2=1024$ 个局部费用。负对照一把全空邻域的费用下界从 2 错改成 3，Lean 必须拒绝。负对照二移除 A 6+8 的几何条件，求解器须返回可满足，原反证须失败。

## 2　原 38 项与一个统一反证 / The original 38 heights

[AnchorCheck](../Strip/AnchorCheck.lean) 的高度表是 $23+2i$，$0\le i<37$，另加 127。每个高度的候选值是 $12m-9$ 至 $12m-4$，含两端。总计 $38\cdot6=228$ 个高度与计数的组合。第 1 节一并排除其中 $38\cdot5=190$ 个。由原来的增删行定理，剩下 38 个命题的合取等价于 $23,25,\ldots,47,81$ 的 14 个单值排除，见 [Period18.thirtyEight](Strip/Period18.lean)。

本节直接排除所有奇高 $m\ge23$ 上的 $p\ge12m-9$。此时

$$
C\le36m+2-3(12m-9)=29,\qquad C+2\le31 .
$$

[WholeBudget](Strip/WholeBudget.lean) 证明四个 $11\times9$ 角块和中段逐格费用的和恰为 $C+2$。四角分别至少 6。把较便宜的一端放在上方，将该端较便宜的半块放在左侧，另端使用相同的横向反射。设这五块的费用依次为 $a,b,c,d,e$。则

$$
a\le b,\quad a+b\le c+d,\quad 2(a+b)\le31,\quad a+b\le15 .
$$

于是 $a\le7$，$b\le15-6=9$，$c,d\le31-18=13$，$e\le31-24=7$。五个非负整数 $a-6,b-6,c-6,d-6,e$ 之和至多 7。[Balanced](Strip/Balanced.lean) 按二叉树分组相加。任一总和达到 8 的分配都导致矛盾。编码可省去已被单块上界排除的分配。

[InteriorCuts](Strip/InteriorCuts.lean) 由连通性推出内部横纵切口都有树边经过。如果边界连续两行或两列没有树格，最外一排有至少 16 个互异格各付 2，合计 $32>31$。[ReleasePair](Strip/ReleasePair.lean) 为每个接触固定点选择一份释放后的全盘补全。从同一份补全中读取该点与一个邻格的颜色。两端分别取 $(8,1)\to(7,1)$、$(7,16)\to(7,15)$ 及其左右反射，共八次。第一个点是被释放的点。仅在它确实是接触固定点时使用对应的改色和保留颜色约束。

**中段压缩。** 两端各计费 11 行，剩下 $m-22$ 行。保留每一列的总费用 $p_j$、中段第 $j$ 和 $j+1$ 列之间是否出现过水平树边，以及中段上下接缝的入边和颜色。若 $m=23$，中段仅一行，首尾两次读取可以落在同一行。推导未要求两行不同。[MiddleColumns](Strip/MiddleColumns.lean) 证明 $\sum p_j=e$，零费用列左右切口的占用相同，上下入边的有无也相同。

若一列有上下入边且 $p_j\le1$，则该列在中段连续，至多一个位置有一条横枝。无横枝时，每个纵线点的两侧都是接触固定点，不使用缺色。该点上下恰一条边带缺色。存在一条横枝时，另要求两端紧贴接缝的外侧行在该列左右为空。若横枝带缺色，观察横枝上方一行。两个侧邻颜色避开缺色与纵向边色，且彼此不同。对侧固定点还必须避开同列的保留颜色，故它与枝端上方的颜色相同。下方同理。枝端上下将得到相同的标签，违反四向标签互异。这个局部反证见 [BranchLabel.avoid](Strip/BranchLabel.lean)。

因此在 [ColumnParity](Strip/ColumnParity.lean) 所列条件下，沿纵线每经过一格，“边带缺色”恰好翻转一次。$m-22$ 是奇数，上下入边恰一条带缺色。这里的奇偶性来自真实高度，压缩模型没有假设端部之间的距离固定。

[GlobalUpper](Strip/GlobalUpper.lean) 从同一棵树和同一套色标提取 [Bridge31.Link](Strip/Bridge31.lean) 的全部数据。[BridgeDB](Strip/BridgeDB.lean) 把这些必要条件变成子句。每一个子句都附带 Lean 证明。只需要真实反例必然给出一组满足赋值，不需要由任意满足赋值恢复棋盘。

The bridge uses two 11-row ends, the charges of the 18 middle columns, and the horizontal cuts they meet. A column of cost at most one with both seams occupied is continuous. If the column has a branch, clear flanks at the seams prevent the missing colour from escaping through it. Alternation across an odd number of middle rows then gives the endpoint constraint. A single contradiction suffices for every odd height at least 23. The separate experiments in [whole](whole/README.md) use a full board for each of the fourteen remaining checks.

### 证书与信任边界 / Certificate and trust

[bridge31.lrat.gz](bridge31.lrat.gz) 包含最后一项压缩证明所需的所有提示。13,323 个原子、88,794 条初始子句，按证明依赖回溯裁剪并缩短推导后，保留 63,618 条推导、986,158 个传播提示，共 8,926,735 字节。它与独立整板实验的 14 份流式证书不同，不能互换。

[KDenial](Strip/KDenial.lean) 用这些提示产生普通 Lean 证明项。[Verified18.exactThree](Strip/Verified18.lean) 将排除结论同 `AnchorCheck.bracket` 的下界合并，得到

$$
H_3(m,18)=12m-10\quad (m\ge23,\ m\text{ odd}).
$$

`Verified18.all38` 直接证明 `AnchorCheck.tests 37 = true`。这里检查的是原始棋盘上的任意反例。无需对整个棋盘穷举，也无需将外部 UNSAT 结论作为公理。

The checker exports the exact initial clauses, type checks them, and cross-checks the saved proof with a separate C++ verifier. Removing the final empty clause must fail. The compression procedure is outside the trusted base. Both proof generation and compression can be faulty without affecting soundness, since Lean must reconstruct a valid proof from whatever hints they supply.

## 3　二色极值的六行递推 / A six-row step for two colours

### 3.1　插入与缩短

标准行的 18 格全属于临界树，内侧 16 列没有上下伸出的树边。上下两侧分别记为长 $h,k$、指定数 $p,q$ 的两段，$m=h+1+k$。标准行没有指定格，故总数正好是 $p+q$。

[CapRows](Strip/CapRows.lean) 用两侧能达到的完整末行描述拼接可行性，并逐点保留释放后的可补全性。[CapLock](Strip/CapLock.lean) 在标准切口锁定两种交替颜色的次序。通过一致换色匹配次序后可交换兼容的端部。[CapClose](Strip/CapClose.lean) 给出任意一侧的闭合公式

$$
(h,p)\longmapsto (h+3t+2,p+34t+18), \qquad t\ge0 .
$$

[CapExtend](Strip/CapExtend.lean) 在标准行处插入两段已证的三行构造，增加 $2\cdot3=6$ 行和 $2\cdot34=68$ 个指定格。证明包括插入区域内部的逐点释放。

若两条标准行相距 $3t$，$t\ge2$，中间有 $3t-1$ 行。设其指定数为 $p_0$。用长 1 和 $3t+1$ 的两端封口，连两条分隔行，得到高 $(3t-1)+1+(3t+1)+2=6t+3$、指定数 $p_0+34t+36$ 的极小冲突。应用二色上界

$$
3(p_0+34t+36)\le34(6t+3)+6=204t+108
$$

得 $3p_0\le102t$，即 $p_0\le34t$。把原来的两个外段用 $t-2$ 段构造重接，少 6 行，损失至多 $34t-34(t-2)=68$。详见 [CapShorten](Strip/CapShorten.lean)。

### 3.2　标准行数与例外位置

按零基行号，在 $2\le y\le m-3$ 内收集所有标准行成集合 $S$。令 $D=34m+6-3p$。[PackRows.densityWide](Strip/PackRows.lean) 给出

$$
m+3p\le34m+12+3|S|,\qquad m\le D+6+3|S|.
$$

计费细节在 [PackNorth](Strip/PackNorth.lean)、[PackMirror](Strip/PackMirror.lean) 和 [PackSum](Strip/PackSum.lean)。对相邻三个计费行外加两行缓冲，排除满足局部规则且费用依次至多 $3,2,4$ 的组合，反射再排除 $4,2,3$。每个内部组先扣去保证的 2，剩余为 $d$。剩余 0 的行若没有标准行豁免，就要从两邻行共收两个半单位。每个相邻行能向每侧各给 $\max(d-1,0)$ 个半单位。每条标准行最多豁免三个请求。按区间求和即得上式，端部常数保留在 [PackBill](Strip/PackBill.lean) 和 [PackRange](Strip/PackRange.lean)。

对极值，已证下界给 $D\le62$。若 $m\equiv1\pmod3$，还有 $D\le34$。所以当 $m\ge69$ 或处在后一余类且 $m\ge41$，有 $D\le m-7$。上式迫使 $|S|\ge1$，于是可以插入六行。

反向假设 $m+6$ 的极值超过 $H_2(m)+68$。因计数为整数，其赤字 $D'$ 满足

$$
D'\le34(m+6)+6-3(H_2(m)+69)=D-3\le m-10.
$$

于是 $m+6\le D'+6+3|S'|\le m-4+3|S'|$，即 $3|S'|\ge10$，至少有四个不同的标准行。

[Early18](Strip/Early18.lean) 说明四个就够。把 $m+6$ 行切成 $h+1+k$。若 $h=3t+7$，用闭合公式封住另一段，高度 $k+3t+2=m$，有 $q+34t+18\le H_2(m)$。对长 $h$ 的一端另取 $b=1-(h\bmod2)$ 使封口高度为奇数，故

$$
3(p+34b+18)\le34(h+3b+2)+6
\ \Longrightarrow\ 3p\le34h+20=102t+258 .
$$

所以 $p\le34t+86$，相加得 $p+q\le H_2(m)+68$，矛盾。两段地位对称。因此长为 1 模 3 的端部只能是 4 行，因为各端至少有两行。若两端各有一个长 4 的切口，[CapDouble.trim](Strip/CapDouble.lean) 把两段同时换成一行，每段最多损失 $52-18=34$ 枚，再得矛盾。

$m$ 为 3 的倍数时直接用已证等式。其余情况下，除至多一个 4 行例外外，$h,k$ 均只能是 0 或 2 模 3，并且 $h+k=m+5$。当 $m\equiv1$ 时两者只能都为 0，当 $m\equiv2$ 时只能都为 2。非例外位置至多占两个模 6 余类，四个位置必有两个同余。第 3.1 节的缩短引出最后一个矛盾。

这就证明 $H_2(m+6)=H_2(m)+68$ 对奇数 $m\ge69$ 成立，也对 $m\ge41$ 且 $m\equiv1\pmod3$ 的奇数成立。$67\equiv1\pmod3$，所以统一起点可以取 67。

The deficit estimate forces one standard cut for insertion. A strict failure of the reverse inequality would force four cuts on the larger board. At most one cut is exceptional. The other cuts occupy at most two residue classes modulo six. Two cuts in one class permit shortening by six rows. The argument keeps the same critical tree when locating these cuts.

### 3.3　再处理 37 和 65 行 / Two borderline heights

这里的编号从 0 开始。取 $(m,c)=(37,21),(65,35)$，都有 $m+5=2c$。写

$$
D_m=34m+6-3H_2(m),\qquad d(h,p)=34h+20-3p .
$$

由已有下界 $H_2(37)\ge410,H_2(65)\ge718$，分别有 $D_{37}\le1264-1230=34$ 和 $D_{65}\le2216-2154=62$，即 $D_m\le m-3$。

**向上插入。** 若 $H_2(m)\le11m+3$，则 $H_2(m)+68$ 分别至多 $410+68=478$ 和 $718+68=786$，已有 43、71 行见证提供这两个下界。否则取极值棋盘，$p\ge11m+4$。若第 2 至 $m-3$ 行有标准行，插入两段梳形即可。若无，则区间要求 $m-6$ 单位超额费用，但全板至多有

$$
34m+6-3p\le34m+6-3(11m+4)=m-6 .
$$

故未用的第一组费用只能恰为 2。[FirstCharge.standard](Strip/FirstCharge.lean) 用两个顶角各自必要的一枚费用，排除顶行松格和次行内侧转弯。顶行中树点仅可能在第 1、16 列。邻近钉子迫使次行的树向两侧延伸，若这两个位置有树点就会多出一次转弯。因此顶行全是钉子，次行全是树点，上下两侧的内部格不能入树。次行即标准行，仍可插入。

**向下缩短。** 若 $N=m+6$ 行上有 $P>H_2(m)+68$，因 $34\cdot6=3\cdot68$，整板费用 $D=34N+6-3P\le D_m-3\le m-6$。第 3.2 节的换端排除法仍适用。若全是长 4 的例外，则至多一个，故有长度 $N-7$ 的内部区间无标准行。这会给出 $D\ge N-9=m-3$，矛盾。因此存在普通标准行，其两侧长度 $h,k$ 满足 $h+k=2c$ 且 $h\equiv k\equiv c\pmod3$。两侧钉数 $p+q=P$，于是

$$
d(h,p)+d(k,q)=34(N-1)+40-3P=D.
$$

[HalfPaid](Strip/HalfPaid.lean) 对任一侧证明 $2d(h,p)+2\ge D_m$。

1. 若 $h<c$，则 $h\le c-3$。两份同端加一空行共 $2h+1\le2c-5=m$ 行。补入 $(m-2h-1)/3$ 段梳形，保持总费用 $2d(h,p)$。极值定义给出 $2d(h,p)\ge D_m$。
2. 若更早有同余标准行，用 [CapGap.factor](Strip/CapGap.lean) 把端部费用分解为较短端部与中间段费用之和。中间段先接长 1 的梳形端，是真正可拼接的端部。每段费用非负，故可按长度归纳。
3. 若 $h=c$ 且第 4 行标准，取该处与终点之间的段，补一行端后长 $h-4+1=c-3$。其费用不超过原端，回到第 1 种情形。
4. 其余情况下，若 $h=c$，从第 2 行起取 $c-3$ 个位置。若 $h\ge c+3$，从第 5 行起取同样多的位置。上述区间不包含早先的同余切口，也避开两端例外。[PinCuts](Strip/PinCuts.lean) 证明标准行等价于空行两侧各有 16 枚内部钉子。因此 [ThinEnd](Strip/ThinEnd.lean) 重新封口时区间仍然没有标准行。加 $3t+2$ 行和 $34t+18$ 枚钉子，取 $t=0$ 或 $1$ 使总行数为奇数。由
   $$
   (c-3)+3(p+34t+18)\le34(h+3t+2)+8
   $$
   消去 $102t$，得 $(c-3)+3p\le34h+22$，即 $d(h,p)\ge c-5$。所以 $2d(h,p)+2\ge2c-8=m-3\ge D_m$。

反射后相加得 $2D+4\ge2D_m$，与 $D\le D_m-3$ 矛盾。[HalfDown](Strip/HalfDown.lean) 与向上插入合并，证明两处六行递推均成立。61 行由模 3 余 1 的情形覆盖，63 行由 3 的倍数覆盖，65 行由本节覆盖，其后已有第 3.2 节。因此可以统一从 61 行开始。

The two borderline increments are unconditional. A strict excess on the larger board would reduce the total deficit by at least three. Reflecting a short end and closing a long one show that the two ends together can save at most two. The argument uses the actual optimum in the smaller rectangle, even if its proposed formula were to fail.

## 4　最小周期与最早起点 / Least period and first height

三色精确公式给出 $H_3(m+6)-H_3(m)=12\cdot6=72$。从奇高 61 起，$\Delta$ 的增量是 $72-68=4$。于是 $R(m+6)-R(m)=3\cdot4-2\cdot6=0$。反过来，任一正偶周期 $t$ 满足

$$
3(\Delta(m+t)-\Delta(m))=2t.
$$

左侧被 3 整除，所以 $3\mid t$。又 $2\mid t$，得到 $6\mid t$。六的每个正倍数都可以迭代取得。这同时证明存在性和最小性。

若某个周期能从不晚于 15 的奇高开始，取 $t=6k$，$k\ge1$。已有 $H_3(15)\ge172$，$H_2(15)=34\cdot5+2=172$，所以 $R(15)\ge-30$。但 $n=15+2t\ge27$ 是 3 的倍数。第 1 节已给出 $H_3(n)\le12n-9$，二色恰为 $34n/3+2$。代入得 $R(n)\le36n-27-34n-6-2n=-33$，与 $R(n)=R(15)$ 矛盾。因此 $17\le B\le61$。用三色精确公式还可把 $-33$ 改成 $-36$。

[SixPeriod.locate](Strip/SixPeriod.lean) 从一个已知有效的高度逐次回退两行，直到前一奇高的增量失败。若更早能有更大周期，按该周期把失败点和平移 6 后的点同时移进已稳定的尾部，又会推出该点的增量正确，矛盾。这说明同一个最早奇起点适用于所有正偶周期。`Profile` 的量词见 [Concrete](../Strip/Concrete.lean)。

### 恰为 25 的必要充分条件

令 $G(m)$ 表示 $H_2(m+6)=H_2(m)+68$。从 23 开始，三色公式保证 $\Delta(m+6)=\Delta(m)+4$ 与 $G(m)$ 等价。若要求起点为 25，则 23 必须失败。25 至 59 的奇高中，3 的倍数已取等，1 模 3 的奇高从 37 起也已取等。逐一删去这些高度，[Verified18.onset25](Strip/Verified18.lean) 得到精确判据

$$
B=25\iff
\neg G(23)\ \land\
\bigwedge_{m\in\{25,29,31,35,41,47,53,59\}}G(m).
$$

这是八次成功和一次失败的要求，仍未在内核中逐一证实。较早的 [19 次差值比较](Strip/Start18.lean) 给出另一个等价判据。其中 25 至 49 有 13 次，51 至 81 合并为 1 次，53、59、65 有 3 次，71 至 83 合并为 1 次，另有 23 的反例，共 $13+1+3+1+1=19$。该版本对三色部分只需超额的单调性和稳定性。

The condition at 23 is essential. The eight equalities alone would prove only that 25 works. The comparison at 23 forces it to be the first legal odd height. Neither the list length nor the equivalence proves the comparisons.

**数值核对 / Conditional arithmetic.** 在候选二色公式和 $H_2(23)=244$ 下，以下数值可由代入直接核对。表中二色上界仍是外部计算结果。这个表不向 Lean 引入任何假设。

| $m$ | $H_2(m)$ | $H_2(m+6)$ | 增量 | $R(m+6)-R(m)$ |
|---:|---:|---:|---:|---:|
| 23 | 244 | 310 | 66 | 6 |
| 25 | 274 | 342 | 68 | 0 |
| 29 | 310 | 378 | 68 | 0 |
| 31 | 342 | 410 | 68 | 0 |
| 35 | 378 | 446 | 68 | 0 |
| 41 | 446 | 514 | 68 | 0 |
| 47 | 514 | 582 | 68 | 0 |
| 53 | 582 | 650 | 68 | 0 |
| 59 | 650 | 718 | 68 | 0 |

最后一列用 $3(72-\text{增量})-12$ 计算。特别地，$H_3(23)=266$ 和 $H_3(29)=338$ 已无条件成立。代入表中二色数值得 $R(23)=3(266-244)-46=20$，$R(29)=3(338-310)-58=26$。若只知道 $H_2(23)\ge244$ 和 $H_2(29)\le310$，同样能得到 $R(23)\le20<26\le R(29)$。前者在 Lean 中有见证，后者尚未证明。

These are the numerical predictions at the nine comparisons. The two-colour upper bounds in the table are external to the Lean proof. In particular, proving the upper bound 310 at height 29 would suffice for the strict comparison at 23 because the lower bound 244 is already certified.

## 5　两条闭式的另一条检验路径 / Separate exact formulas

较强的主张是 $m=3q+r$，$m\ge25$ 为奇数时 $H_2(m)=34q+2+2[r=2]$。记这个右侧为 $T(m)$。三色已完全确定，所以 [Verified18.formulas](Strip/Verified18.lean) 给出两条闭式与 [SixtyEight.tests](Strip/SixtyEight.lean) 的等价性。两条闭式足以推出最早起点 25。第 4 节的必要充分判据允许各余类有不同于猜测的常数项，因此无需先取得两条闭式。

若最小反例高度 $m\ge31$，在标准行处把两段分别用已证方法闭合为较短的奇高。若能闭合至 $[25,m)$，则由最小性，两侧均服从闭合上界，合并即得矛盾。长 4 的例外若在两端同时出现可以双端缩短。否则有长 $m-8$ 的区间没有标准行。[Ten.charge](Strip/Ten.lean) 在该区间应用

$$
(m-8)+3p\le34m+8,\qquad 3p\le33m+16 .
$$

因此 $p\le11m+5$。在 29 行先用 $\lfloor(34\cdot29+6)/3\rfloor=330$。[Cap25](Strip/Cap25.lean) 在 29 行检验成立的条件下才处理 25 行。若有标准行，使用一行与两行的端盖把两段分别送到 27 或 29 行。无标准行时有 $21+3p\le34\cdot25+8=858$，故 $p\le279$。检验 29 不依赖 25 的结论。

| 奇高 | 下界 $T(m)$ | 待排除的指定数，含两端 | 数量 |
|---:|---:|---:|---:|
| 25 | 274 | 275–279 | 5 |
| 29 | 310 | 311–325 | 15 |
| 31 | 342 | 343–346 | 4 |
| 35 | 378 | 379–390 | 12 |
| 37 | 410 | 411–412 | 2 |
| 41 | 446 | 447–456 | 10 |
| 47 | 514 | 515–522 | 8 |
| 53 | 582 | 583–588 | 6 |
| 59 | 650 | 651–654 | 4 |
| 65 | 718 | 719–720 | 2 |

$5+15+4+12+2+10+8+6+4+2=68$。这张表是反例的候选范围。它与 9 次比较是两条路径。

**29 行的进一步缩减。** 先保留 311 至 325 的排除，再利用它们排除 326 至 330。[Block29](Strip/Block29.lean) 只用其中 311 至 319 做定位。设反例为极值棋盘，$d=34\cdot29+6-3P=992-3P$，则当 $326\le P\le330$ 时 $d=14,11,8,5,2$。任意连续 $d+3$ 个内部位置必有标准行，否则区间收费要求 $d\ge(d+3)-2=d+1$。在标准行处分段。

* 若一端长为 2 模 3，则另一端也如此，因为端长之和为 28。任一端与已证的长 2、重 18 的端部同拼到 29 行，后者费用 $68+20-54=34$。若前者费用小于 28，拼成的总费用在 34 到 61 之间，整板重量在 311 至 319 之间，矛盾。于是两端费用至少 $2\cdot28=56>d$。
* 若开头或结尾的第一个窗口中有长度为 0 模 3 的端部，则它长至多 $d+4$。若均无，沿棋盘从上往下滑动窗口，较早的标准行在位置 1 模 3，最后一个窗口中的位置只能是 0 模 3。第一次转变时的两个标准行 $y,z$ 满足 $z-y\le d+3$。中间段补一行端得到长 $z-y+1\equiv0\pmod3$ 的端部，仍不超过 $d+4$。
* 得到的端部费用不超过 $d$。与长 1 的零费用端重新拼到 29 行，极值性迫使费用至少为 $d$，故恰为 $d$。

当 $d=14,11$ 时，复制这段并补足到 $37,31$ 行，所需长度分别至多 $2(14+4)+1=37$ 与 $2(11+4)+1=31$。钉数分别为 $(1264-28)/3=412$ 与 $(1060-22)/3=346$，已在表中。当 $d\le8$ 时改接 [ShortCap.piece](Strip/ShortCap.lean) 的长 7、重 69 的端部，费用 $34\cdot7+20-3\cdot69=51$。长至多 $12+1+7=20$，可补到 29，得到 $(992-51-d)/3$ 即 311、312、313，亦已排除。该见证由九行棋盘给出，Lean 检查不可补全及 $69+18=87$ 种单钉释放。可在本目录以 `python3 -B -O generate_cap.py --check` 复查生成结果。将 73 项缩为 68 项不需要假定表中排除已经成立。

For the stronger claim about both exact formulas, [SixtyEight.reduce](Strip/SixtyEight.lean) reduces the former 73 single-count exclusions to 68. At height 29 the five highest counts would produce a lower forbidden count at the same height or an already listed count at height 31 or 37. The new cap is checked in the kernel. The remaining 68 exclusions have not been proved there.

**现有纯数值条件的局限。** [PackLimit](Strip/PackLimit.lean) 令两端最近的四个内部组各付 2，其他内部组各付 3。费用为 $4\cdot2+(m-6)\cdot3=3m-10$。取 $p=11m+4$，则 $3p+3m-10=36m+2$。全部无标准行区间不等式等价于 $p\le11m+4$，各高度仍有 $5+13+3+11+1+9+7+5+3+1=58$ 个超界计数与这些不等式相容。[LocalObstruction](Strip/LocalObstruction.lean) 还给出一组不连通的局部配置。两者都不能当作实际棋盘反例。

## 6　重放 / Reproduction

Use Lean 4.22.0 with its bundled CaDiCaL, Python 3.10 or newer and a C++17 compiler. Run at the repository root. Temporary Lean objects consume several GiB. The first command rebuilds the Lean proof and checks the stored bridge trace. The second runs the independent full-board experiment.

```sh
python3 -B -O formal/period/check_period.py --lean "$(command -v lean)" \
  --check outputs/odd-formal-period18-2026-12-29-r2.json
python3 -B -O formal/period/whole/whole.py --lean "$(command -v lean)" --jobs 2 \
  --check outputs/odd-18-whole-2026-12-29-r1.json
```

[核验脚本](check_period.py) 在独立临时目录编译，检查警告、源码摘要、输入清单、生成费用表、初始子句、负对照及传递公理依赖。只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集。`#print axioms` 只能检查依赖，故还须核对定理类型。`Verified18.results` 中三色等式、38 项合取、六行递推、周期分类、起点区间均为直接结论。最后两项是等价式。

## 7　相近文献与原创性 / Prior work and scope

* [R. Briceño, Definition 4.2](https://arxiv.org/pdf/1411.2289) 讨论符号动力系统中每个真子限制都能延拓的禁配模式。这里固定有限矩形和边框，并限制指定色数。
* [On some coloring problems in grids](https://doi.org/10.1016/j.tcs.2012.10.046) 涉及格图上的列表着色与预着色延拓的复杂性。这里极大化极小冲突中的指定格数。
* [M. Goto and K. M. Kobayashi, Connected domination in grid graphs](https://arxiv.org/abs/2109.14108) 研究格图连通支配。临界树另有四向标签与逐点释放约束。

检索覆盖中英文的格图预着色延拓、极小不可延拓模式、连通支配及固定宽度周期。所查材料中未定位到模型、宽度、余项和周期完全相同的定理。这是有范围的文献核对，不构成首创性证明。周期和 25 的候选起点在本项目先前的计算中已经出现。这里新增的证据是从格图定义出发的证明及其可核验边界。通用周期性、SAT、RUP 和临界障碍的思想均有既有背景。本项目不声称得到了新的四色定理证明。

The earlier audit at [2bae950](https://github.com/Qinzi27/four-color-edge-recursion/tree/2bae9506a3283399ceefa9143a1cc6d5e8371a82/formal/period) uses the bound 67, eleven comparisons and 73 counts. Run each audit at its own commit. The exact candidate predates this branch within the project. The contribution documented here is its partial formal verification and the explicit distinction between proved statements and residual tests. The search does not establish priority. AI assistance was used for proof exploration, implementation and review.
