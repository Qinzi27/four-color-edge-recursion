# 八面体与单极固定双锥的原创性核对

2026-12-23 · 检索笔记 · [数学陈述与证明](OCTAHEDRON_PROJECTION-2026-12-23.md) · [可复算证据](OCTAHEDRON_EVIDENCE-2026-12-23.md)

**判断。** 八面体能着色、按轮心分情况、二色交替、菱形对角等色、奇圈迫使两极等色、用路径一致性与小树宽做恢复，都不宜单独主张首创。本次较值得保留的是把“从未删掉正确解”与“每个剩余候选都能兑现”区分开来，给出关于所有列表的两个充要条件，再刻画现有结构规则何时能恢复全部二元投影。公开检索未定位到完全相同的定理。这只能说明有明确的后续查新对象。

**English assessment.** The candidate contribution is the pair of universal characterizations for the anchored suspension, together with a sufficient condition for exact binary projections under two existing equality rules. The elementary coloring moves, the constraint-network framework and decomposition methods have precedents. Priority remains unverified.

## 1　与最接近的文献逐项比较

| 来源与定位 | 可以从已有工作取得的部分 | 本次需要另外论证的部分 |
|---|---|---|
| Erdős、Rubin、Taylor，[Choosability in Graphs](https://users.renyi.hu/~p_erdos/1980-07.pdf)，印刷页 131–132 | 偶圈二可选性及相应分类 | 固定轮心后的条件列表允许单元素。要求保住预先选定的值或颜色对，比只找一个可行着色多了量词 |
| [Hall numbers of complete multipartite graphs, 2-trees, and wheels](https://doi.org/10.61091/um127-09)，Utilitas Mathematica 127，第 4 节，定理 4.1，情形 1 | 对三元列表先给轮心选色，再利用偶圈二可选性。这里以轮图总点数记奇偶，本文以圈长记奇偶 | 该段并未论证任意大小的列表经 PC 后所有单点或所有颜色对都有支持 |
| Montanari，[Networks of Constraints](https://ics.uci.edu/~dechter/courses/ics-276/spring-19/reading/montanari.pdf)，Information Sciences 7，1974，§5 引理 5.1 与定理 5.1 | 闭包与最小网络，树、相对于指定端点的串并联子网及接树。一个圈的两条弧是典型例子 | 轮图有额外的公共轮心。指定轮心异色时要把对同一轮心值的支持同时落实到整圈，不能直接套用圈的结论 |
| Dechter、Pearl，[Tree-Clustering Schemes for Constraint-Processing](https://cdn.aaai.org/AAAI/1988/AAAI88-027.pdf)，AAAI 1988，第 4 节 | 宽度、诱导宽度与一致性处理，较小分隔集上的拼接是成熟方法 | 本例要先证明树宽三的局部子图也能完成指定端点。第 5 节应用这条局部结论，分解方法本身已有先例 |
| Debruyne、Bessière，[Domain Filtering Consistencies](https://arxiv.org/pdf/1106.0671)，JAIR 14，2001，定理 8 | 强路径一致性蕴含单值弧一致性。固定一点后看其他点的条件域属于已知推理 | 本文用共同二色集和底图二部性，把条件弧支持提升为完整解，并证明必要性 |
| Martín H.，[Solving Hard Computational Problems Efficiently](https://doi.org/10.1371/journal.pone.0053437)，PLOS ONE 2013，定义 2、算法 1 | 三着色下的菱形收缩有明确先例 | 这里只引用局部等色动作。四色情形需要先证明四点共用至多三色，再证明这些等式经 PC 足以使同一分量的二元投影精确 |
| van Beek、Dechter，[On the Minimality and Global Consistency of Row-Convex Constraint Networks](https://cs.uwaterloo.ca/~vanbeek/Publications/jacm95.pdf)，JACM 42，1995，定理 1 | 可同时行凸化的路径一致网络最小且全局一致 | 三色异色矩阵无论如何排三列，总有一行的唯一零落在中间，呈 101，故不满足该充分条件。本例还存在两两有支持、三者联合无解的具体预赋值 |

奇圈等式可直接从两色交替推得，项目内的[公共邻点奇圈](../scripts/quaternary_odd_cycle_eq.py)和[条件菱形](../scripts/quaternary_conditional_diamond.py)代码早已存在。这里不主张发明这两个动作。面身份、原始边与逻辑关系的区分继承 Qinzi27 的线侧研究框架。

## 2　优先核查的三条陈述

令 $F$ 是底图，$r,h$ 是两个不相邻的全邻极点，固定 $r=t$，允许四名中的任意一元列表和附树。所有“对全部列表”均包括正确识别无解。

1. 若 $\operatorname{tw}(F)\le2$，普通 PC 对所有列表恢复精确一元投影，当且仅当 $F$ 二部。
2. 无需树宽假设，普通 PC 对所有列表恢复精确的一元、二元投影，当且仅当 $\Delta(F)\le1$。
3. 若 $F$ 是仙人掌森林，加入公共邻点奇圈等式、三色条件菱形等式并闭合，全部保留对都能兑现。由此得到带至多两个接点的局部子图在二宽外部中的有条件拼接推论。

第 1、2 项的充要条件最便于与既有分类定理比对。第 3 项的价值在于说明哪些已实现的规则足够，尚未证明所给图族最大或规则集最小。实验中的 19 类、136 个带标号输入是本项目指定输入语言的可复现统计，不构成文献优先权。单篇论文是否足够有分量，还取决于一般性、近邻定理的包含关系及更广图族上的结论。

## 3　检索范围与保守表述

检索覆盖公开可访问的论文、期刊页面和学术讲义，组合使用 path consistency、minimal network、row convexity、singleton arc consistency、series-parallel、list coloring、precoloring extension、bipyramid、double wheel、octahedron、cactus、diamond contraction 等词。按“同一图族、同一初锚、任意列表、同一闭包、同一投影阶数”五项核对。限制在不同方向的论文可能使用 suspension、join、conservative CSP、partial assignment extension、local consistency 等不同术语，或者只给出一个可推得本结论的更一般定理。

尚未做完整的引文追踪、付费数据库穷尽检索或同行评议。稳妥的写法为“本项目给出以下刻画和独立证明”。英文可用 *We give two characterizations of projection exactness for anchored graph suspensions and a sufficient closure criterion for cactus bases.* 暂不写 first、novel proof of the Four-Color Theorem 或任意平面图完备。
