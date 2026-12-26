# 三点接口的原创性评估

2026-12-23 · [精确陈述及完整证明](TRIPLE_INTERFACE-2026-12-23.md) · [有限核查](TRIPLE_EVIDENCE-2026-12-23.md)

**结论。** 最值得单独查新的结果是单极固定双锥在任意独立列表下，误判数和最少附加关系表数的闭式公式。仅仅发现两两兼容却无法共同实现，或改用三元表和树分解，都有早于本项目的理论背景。公开资料的有限检索未定位到与本次两个公式及其量词完全相同的定理。没有确认全球优先权。

**English assessment.** The strongest candidate contribution is a list-sensitive characterization of lossless projection on the core of an anchored bipyramid, including the exact excess count and the minimum number of additional bounded-arity scopes in a direct conjunctive representation. The distinction between pair support and simultaneous realizability, relational decomposition, and propagation along a join tree are established ideas. No priority claim is made.

## 1　既有研究分别解决什么

| 文献和原文位置 | 与本题的联系 | 不能从所引陈述直接得到的部分 |
|---|---|---|
| Montanari, [Networks of Constraints](https://ics.uci.edu/~dechter/courses/ics-276/spring-19/reading/montanari.pdf), 1974, §5, Lemma 5.1 与 Theorem 5.1 | 二元最小网络，树和相对指定端点的串并联网络。单个圈上两条弧的拼接与之相符 | 当额外的轮心也是显示变量时，何种二元见证可以共用一个轮心取值 |
| Dechter, [From local to global consistency](https://www.cs.cmu.edu/~arielpro/mfai_papers/aij92.pdf), 1992, 印刷页 92–93，Corollary 3.2 与 Lemma 3.3 | 讨论诱导关系能否无损拆成二元约束，并以给邻点分配互异颜色说明局部赋值不能向中心延伸。星形的颜色耗尽属于这一类现象 | 本例额外要求每一对颜色都有完整见证，还要在指定原图的同一对偶面上实现 |
| Dechter 与 Pearl, [Structure identification in relational data](https://doi.org/10.1016/0004-3702(92)90009-M), 1992 | 从给定关系识别具有特定结构的等价约束网络 | 本文指定了图族、锚点和列表，直接从列表和圈上间隙求出保留哪些高阶位置 |
| Gottlob, [On Minimal Constraint Networks](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf), 2012, Proposition 4.2、Theorem 4.2 | 用全部低阶投影的自然连接判定关系能否由这些元数的约束表示。一般关系上的判定问题已有复杂性结果 | 一般判定的难度不能推出一个固定四色三点表很难。本次关键是给定双锥上的精确数量和上下界 |
| Beeri、Fagin、Maier、Yannakakis, [On the Desirability of Acyclic Database Schemes](https://s3.us.cloud-object-storage.appdomain.cloud/res-files/500-jacm83a.pdf), 1983, Theorem 3.4，尤其第 7–10 项 | 无环关系模式、连接树、连通出现性及完整归约。整张袋表之间按完整交集传递有经典依据 | 先把一张三列关系拆成三张二列表会形成环状模式，不能把连接树定理当作这种拆分必然无损的理由 |
| [Hall numbers of complete multipartite graphs, 2-trees, and wheels](https://doi.org/10.61091/um127-09), 2026, §4, Theorem 4.1 | 按轮心分情况、圈上交替和列表耗尽已有明确使用 | 本题针对任意选中的圈点和指定列表，统计投影丢失的联合信息 |
| Dvořák、Moore、Seifrtová、Šámal, [Precoloring extension in planar near-Eulerian-triangulations](https://research-explorer.ista.ac.at/download/19879/19887), 2025, Theorem 2 | 在文中规定的近欧拉三角剖分上，给定长度至多五的外圈预着色可线性时间判定延拓 | 预先给定整圈颜色的判定与只暴露三个点、统计精确关系及其最小表示是不同问题。本次五边形未经该文所有图类条件验证 |

第 3.3 引理所说的局部一致性，涉及小规模部分赋值能否向下一点扩展。本文的接口对有更明确的输入标准，每一个值对已经能扩展至整个原始块。两者的量词要分清。同样，约束网络中的 minimal 通常指所有保留关系元组都可以兑现，不能据此说关系表的数量最少。

## 2　项目内部先例

[2026-09-20 的共同边界报告](JOINT_BOUNDARY_THEORY-2026-09-20.md)已经在 $K_2\vee3K_1$ 说明三个公共邻点至多用两种颜色。[原三口样例](../outputs/three-port-example-2026-09-20.json)有 $4^3-4\cdot3\cdot2=64-24=40$ 个可行边界赋值。任意两个接口的颜色都可通过令第三点重复其中一色来实现。于是二元拼接保留全部 64 行，已有 24 个多余组合。这一现象在仓库中有明确先例。

[本轮之前的八面体研究](OCTAHEDRON_PROJECTION-2026-12-23.md)已给出 $(h,a,c)=(1,3,4)$ 的三点障碍，并处理了至多两个接点。当前工作从这个问题出发，保留 Qinzi27 的线侧、真共边与落色语义，不将旧例或已有动作重复计作新成果。

## 3　可以怎样表述候选贡献

对平面双锥，固定一极 $r=t$，只允许一元列表和异色边。若另一极 $h$ 和至少两个圈点被选中，且圈长为偶数，按主文定义可实现两种方向并可切换至 $h=t$ 的颜色集合 $A$。对每个此类颜色，删除能以第三色打断交替的未观测弧段标记。若 $A$ 非空，余下分量数 $b$ 共同确定两项指标。

- 二元拼接多出的接口元组数恰为 $|A|(2^b-2)$。
- 已有精确一元、二元表，只许在显示变量上直接合取关系表且不用辅助变量，每张附加表元数至多 $k\ge3$ 时，最少张数为 $\lceil(b-1)/(k-2)\rceil$。另外给出了能否使用某组指定位置的连通性判据。

最有辨识度的步骤是证明所有混合方向都有共同的 $h=t$ 圈点见证，从而任何不看 $h$ 的附加表都排除不了它们。最后的连通性计数本身是初等的。三点表生成器、树上传递和实图反例是应用与可复算证据。论文题目可用 *Lossless projections and minimum additional constraint scopes for list four-colorings of anchored bipyramids*。

公开检索组合使用 anchored bipyramid、double wheel、suspension、list coloring、precoloring extension、rim parity、minimal constraint network、k-decomposability、lossless join、minimum scopes、structure identification 等词，并核对代表性论文原文。相关结论仍可能出现在其他术语下，或是某个一般性结论的特例。没有完成全面引文追踪、付费数据库查新或同行评议。现阶段宜写“给出刻画与证明”，不写“首次发现”或“一般四色定理新证明”。
