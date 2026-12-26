# 二十面体上的三点障碍 / A ternary obstruction on the icosahedron

**命题。** 在第 30 笔的合法地图上，固定外框两面后，存在三条单面着色要求，每一对都能延拓成整图合法四色，三条合取却无解。冻结算法实际先提交其中一条，此时仍允许另外两条搭配。这个多留的色对没有造成错误提交。

**Claim.** On the completed map, three literals extend pairwise but have no common extension. The frozen run actually commits the first literal. Its remaining binary table still admits the incompatible pair. This run nevertheless finishes correctly.

## 1. 面和共边 / Faces and shared boundaries

以下是面标识，数字下标不代表颜色。原图为十二面体平面画法加外框。把每条异面共边转为一条对偶边，重边合并后得到二十面体图及框外叶点。图中两个五环均指对偶图的环。下标按模 5 运算。

| 角色 / Role | 外框外、外框内 / Frame | 外环 / Outer ring | 内环 / Inner ring | 中心 / Hub |
|---|---|---|---|---|
| 符号 / Names | \(p_r,r\) | \(U_0,U_1,U_2,U_3,U_4\) | \(V_0,V_1,V_2,V_3,V_4\) | \(h\) |
| 面 / Face IDs | S0, S1 | S2, S3, S4, S5, S6 | S8, S9, S10, S11, S7 | S12 |

完整简单对偶边集如下。Each of the last six edge types occurs once per index \(i=0,\ldots,4\).

\[
 p_r r,\qquad rU_i,\quad U_iU_{i+1},\quad U_iV_{i-1},\quad U_iV_i,\quad
 V_iV_{i+1},\quad hV_i .
\]

共 \(1+6\cdot5=31\) 对。第 30 笔原始清单的 35 条异面分隔记录中，框边面对出现 5 次，其余 30 对各出现一次。以下始终固定 \(c(p_r)=1,\ c(r)=2\)。

The two frame faces are pinned to 1 and 2. The 35 raw separator records give 31 distinct pairs because the frame pair occurs five times. Face indices have no color meaning.

## 2. 逐对见证及合取反证 / Pair witnesses and contradiction

\[
 A=[c(U_0)=1],\qquad B=[c(V_2)=2],\qquad C=[c(h)=1].
\]

每个数字是一个面色。各行从 S0 到 S12 按数值顺序排列，尤其 S7 是 \(V_4\)。每行分别对原始 35 条记录检查左右面异色，并核查两个锚点。非框边的 30 条也可按上面的六类各验 5 次。

| 满足 / Pair | S0, S1 | S2 至 S6 | S7 至 S11 | S12 | 同色共边 / Violations |
|---|---|---|---|---|---:|
| \(AB\) | 12 | 14343 | 23121 | 4 | 0/35 |
| \(AC\) | 12 | 13134 | 34242 | 1 | 0/35 |
| \(BC\) | 12 | 41313 | 23424 | 1 | 0/35 |

第一行来自实际终局。保留 S0，交换二十面体上 1 与 4 得第三行，S1 仍为 2。再令新 \(U_i,V_i\) 取原 \(U_{i+1},V_{i+1}\) 的颜色即得第二行。旋转保持六类对偶边，故这也给出手算复核。

The first row is the terminal coloring. Exchanging 1 and 4 on the icosahedron while leaving S0 alone gives the third. Shifting both rings by one index then gives the second. Every row satisfies both anchors and all 35 raw inequalities.

若 \(A,B,C\) 同时成立，则依次得到以下结论。

1. S3、S6 都看见 S1 和 S2，排除 2 和 1，只能取 3、4。
2. S9、S11 都看见 S10 和 S12，亦只剩 3、4。
3. S3 与 S9 共边，S6 与 S11 共边。因此每对都恰好占满 \(\{3,4\}\)。
4. S8 看见 S2、S3、S9，S7 看见 S2、S6、S11。两面均排除 1、3、4，只能取 2。
5. S7 与 S8 共边，矛盾。故三元约束 \(\neg A\lor\neg B\lor\neg C\) 有效。由三个见证可知，删掉任一要求后即恢复可解，因而此冲突按包含关系极小。

Under \(ABC\), S3 and S6 see the two colors of S1 and S2. S9 and S11 see the same two colors on S10 and S12. Each edge S3–S9 and S6–S11 therefore uses both 3 and 4. Together with S2 these edges force S8 and S7 respectively to 2, contradicting S7–S8. The three pair witnesses prove inclusion minimality.

## 3. 冻结轨迹上的差异 / What changes after a real commitment

这是对 off 模式第 30 笔的有限核查。颜色对 \((a,b)\) 的位值为 \(2^{4(a-1)+(b-1)}\)。初始 60 个完整解的全部一元和二元投影均与 base、closed 相符。此时 \(AB,AC,BC\) 分别对应掩码 31502、56589、23004 中的位值 2、1、16。

第一次实际提交 \(A\) 后剩 20 个解。trial-1、after-1 均只多留一个二元格，S10、S12 的程序掩码为 22992，真投影为 22976。两者异或为 \(16=2^{4(2-1)+(1-1)}\)，恰是 \(BC\)。保留三元禁配可在 \(A\) 成立时直接删掉该格。初始精确二元投影在增加条件后未必仍然精确。该无解三元组没有被整组提交。

The initial binary table equals the exact projection of 60 solutions. After \(A\), 20 solutions remain and the table has precisely one spurious cell, \(BC\). The ternary clause reduces to \(\neg B\lor\neg C\) under \(A\). Subsequent real commitments leave 10, 4, 2 and 1 solutions. This shows a loss of precision on an actual trajectory, with no loss of extendibility.

## 4. 固定锚点后树宽恰为 5 / Residual treewidth is exactly five

令 \(H\) 为删去两锚点后的简单对偶图。与锚点相连的边变成一元限制。这里计算原二元约束图的结构宽度，不使用颜色推导后的额外简化。采用树宽的消元刻画，每步把待删顶点的剩余邻居补成团，记录邻居数，再删该点。最优次序的最大记录值就是树宽。

**下界。** 五个 \(U_i\) 的度均为 4，其余六点度均为 5。若宽度至多 4，旋转后首步可取 \(U_0\)。邻居 \(U_1,U_4,V_4,V_0\) 间仅缺三边，补入 \(U_1U_4,U_1V_4,U_4V_0\)。每个 \(U_1,U_4\) 失一边、增两边，度升至 5，\(V_4,V_0\) 各失一边、增一边，仍为 5。只剩 \(U_2,U_3\) 度为 4。反射可令第二步取 \(U_2\)。其邻居 \(U_1,U_3,V_1,V_2\) 间补入 \(U_1U_3,U_1V_2,U_3V_1\)。于是 \(U_1\) 的度升至 6，\(U_3\) 升至 5，\(V_1,V_2\) 仍为 5。其余点未变，第三步已无度至多 4 的点，矛盾。

**上界。** 表中仅写 S 后的面编号。逐行补齐右栏邻居间缺边并删左栏顶点，可复核峰值为 5。

| 消去 / Eliminate | 仍在场的邻居 / Surviving neighbors | 度 / Degree |
|---:|---|---:|
| 2 | 3, 6, 7, 8 | 4 |
| 3 | 4, 6, 7, 8, 9 | 5 |
| 5 | 4, 6, 10, 11 | 4 |
| 8 | 4, 6, 7, 9, 12 | 5 |
| 7 | 4, 6, 9, 11, 12 | 5 |
| 4 | 6, 9, 10, 11, 12 | 5 |
| 6 | 9, 10, 11, 12 | 4 |
| 9 | 10, 11, 12 | 3 |
| 10 | 11, 12 | 2 |
| 11 | 12 | 1 |
| 12 | ∅ | 0 |

After removing the pins, any elimination of width at most four must start on the outer ring. By rotation choose \(U_0\). Completing its neighbors to a clique raises both adjacent outer degrees to five, leaving only \(U_2,U_3\) eligible. By reflection choose \(U_2\). Filling its neighborhood raises \(U_3\) to degree five, leaves every inner degree at five and raises \(U_1\) to six. No third move is possible at width four. The table gives an order of width five. Hence \(\operatorname{tw}(H)=5\).

## 5. 证据范围 / Evidence

- 原始面与共边取自 [几何档案](../outputs/coverage-barrier-2026-12-23.geometry.json.gz) 的 prefixes[30].raw。[结构核查](../outputs/coverage-barrier-2026-12-23.check.json) 还对 \(2^{11}=2048\) 个子集做消元动态规划。
- [冻结轨迹](../outputs/barrier-decisions-2026-12-23.runs.json.gz) 第 30 号与[离线核查](../outputs/barrier-decisions-2026-12-23.check.json) 的 cases[30] 对应。完整输入与限额见[决策核查方案](BARRIER_DECISIONS_PROTOCOL-2026-12-23.md)。
- 树宽消元刻画和低阶投影可能丢失高阶条件是一般知识。本例提供可复算的特定几何构造、手算反证及实际轨迹定位。未主张文献首创或普遍完备性。

The example certifies one map and one run. The elimination characterization and the general limitation of low-order projections are standard. No priority or general completeness claim is made.
