# 第 30 步的三点联合障碍 / Joint failures on the rooted icosahedral graph

固定叶面 S0=1、根面 S1=2，另有 11 个自由面。穷举第 30 步的
$\binom{11}{3}4^3=165\times64=10560$ 种三点实名承诺。结果中最值得保留的是
**495 个三点承诺在每一对上都能延拓，合在一起却无解**。它们出现在 55 组位置上。
这里每一对的见证都满足整张图及两个锚，三对可以使用不同的见证。

| 先检查最小的失败子集 | 项数 |
|---|---:|
| 已有一个单点无法延拓 | 3800 |
| 每个单点可延拓，至少一对无法延拓 | 2575 |
| 每对可延拓，三点联合无解 | 495 |
| 三点联合可延拓 | 3690 |

因此无解数为 $3800+2575+495=6870$，通过所有两点检验的项数为
$495+3690=4185$。直接违反已固定端点异色要求的 5700 项已计入前两行。
在 165 组位置中，有 110 组无联合障碍，另 5、20、30 组分别有 3、6、12 个，
得到 $5\times3+20\times6+30\times12=495$。

## 一条可直接核验的推导 / A short forced-color proof

取 S2=1、S10=2、S12=1。在下表中每行按 S0 到 S12 排列。只保留该行左侧的
一对承诺及两个锚时，右侧就是满足所有真实共边的完整解。

| 保留的一对 | S0 至 S12 的颜色 | 核查文件中从 0 起算的解序号 |
|---|---|---:|
| S2=1，S10=2 | 1 2 1 3 1 4 3 4 2 4 2 1 3 | 2 |
| S2=1，S12=1 | 1 2 1 3 1 3 4 3 4 2 4 2 1 | 1 |
| S10=2，S12=1 | 1 2 3 1 3 4 1 4 2 4 2 3 1 | 23 |

同时保留三点时，只需跟踪以下真实共边。

1. S3 邻接 S2、S1，S9 邻接 S12、S10。两者都排除 1、2。因 S3 和 S9 相邻，它们必分别使用 3、4，次序任意。
2. S4 邻接 S3、S9、S1，排除 3、4、2，仅剩 1。
3. S6 邻接 S2、S1，S11 邻接 S12、S10。S6 和 S11 相邻，只能分用 3、4。
4. S5 邻接 S6、S11、S1，仅剩 1。真实边 S4–S5 两端同色，矛盾。

In English, each adjacent pair (S3, S9) and (S6, S11) uses both remaining colors 3 and 4.
Their respective common neighbors S4 and S5 also see S1=2, hence both must take 1.
The edge S4–S5 forbids that equality. Removing any of the three extra pins admits
the corresponding complete word above.

## 对称分类 / Orbit classification

记 $U=(S2,S3,S4,S5,S6)$、$V=(S8,S9,S10,S11,S7)$，$h=S12$。
下标模 5。对 $s\in\{1,-1\}$、$b\in\{0,1,2,3,4\}$，取
$U_i\mapsto U_{si+b}$，$V_i\mapsto V_{si+b+(s-1)/2}$。
这样 $U_i$ 在下环的两个邻点仍对应于新下标及其前一位。上、下极和叶面不动。
另一操作只在自由面置换 1、3、4。颜色 2 不动，叶面 S0 仍为 1，
它唯一的邻点 S1 仍为 2，所以这一步保持所有边异色。两类操作可交换。

只取几何对称 $D_5$ 有 60 轨，$39\times10+21\times5=495$。
只取颜色置换 $S_3$ 有 85 轨，$80\times6+5\times3=495$。
联合群 $D_5\times S_3$ 有 13 轨，$8\times30+4\times60+1\times15=495$。
代表按面编号及对应颜色的数值顺序取最小者。

| 面编号 | 对应颜色 | 轨大小 |
|---|---|---:|
| 2, 4, 11 | 1, 1, 3 | 30 |
| 2, 4, 8 | 1, 3, 4 | 60 |
| 2, 4, 11 | 1, 3, 4 | 30 |
| 2, 7, 9 | 1, 2, 3 | 60 |
| 2, 7, 9 | 1, 3, 4 | 60 |
| 2, 7, 11 | 1, 3, 4 | 60 |
| 2, 9, 11 | 1, 3, 3 | 30 |
| 2, 9, 11 | 1, 3, 4 | 30 |
| **2, 10, 12** | **1, 2, 1** | **15** |
| 7, 8, 9 | 1, 3, 1 | 30 |
| 7, 8, 9 | 1, 3, 4 | 30 |
| 7, 8, 10 | 1, 3, 2 | 30 |
| 7, 8, 10 | 1, 3, 4 | 30 |

加粗一轨恰为 $U_i=h=a,\ V_{i+2}=2$，其中 $i$ 有五种取值，
$a\in\{1,3,4\}$。反射也保持 $V$ 与 $U$ 的下标差 2，因为
$-2-1\equiv2\pmod5$。故上述手推矛盾及两两见证经变换就覆盖这一轨的全部 15 项。

## 证据与边界 / Evidence and scope

三点及两锚固定后，每一项都直接得到宽度至多 3 的消去顺序，额外切点数为零。
生产耗时约 6.71 秒。封存后逐项复核消去证书，并独立从未经合并的真实分隔线做深度优先枚举，
共访问 648 个部分赋值，找到 60 个完整解。核查总耗时约 15.90 秒。全部计数与见证一致，
未知 0，宽度未覆盖 0。全部 10560 项的在线算法可达性均未检验。

These are exhaustive hypothetical pins on one fixed graph. The comparison concerns exact
pair projections and exact triple extension. No online history was tested, and no general
proof or priority claim follows. For the 495 joint failures, the check file lists a
solution index for each of the three pair projections in order 01, 02, 12.

同一前缀 icosahedral-census-2026-12-23 下，plan.json 固定源码及输入，
producer.jsonl.gz 保存全部判定，index.json 封存哈希，check.json 保存见证、轨和复核结果。
复现入口见 docs/ICOSAHEDRAL_CENSUS_PROTOCOL-2026-12-23.md，在未包含同名输出的干净副本中运行。
核查文件 SHA-256 为 f3117968d37ff4f3674e2f37574eaaa3a5e06dc3170ffb40819cf213b81aced6。
