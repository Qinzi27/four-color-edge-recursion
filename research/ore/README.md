# Ore 图的对应着色与边界延拓

**Sharp correspondence coloring bounds for Ore graphs and an exponential gap at the chromatic number**

2026-12-23 · Research draft · [英文全文与证明](ore.tex) · [检验方案](verification/PLAN.md) · [逐项复现](verification/replay.py) · [冻结结果](../../outputs/ore/)

原始线侧递归思路来自 Qinzi27。本稿将一个边界问题推广到一类临界图。我们保留两个端点的颜色，记录内部可以怎样补全，再沿图的拼接顺序递推。论文给出一般性证明，程序单独核对有限实例。本文是 AI 辅助研究稿，尚未经独立同行评审。

## 从一条边到两个计数定理

普通着色要求一条边两端不取相同颜色。对应着色（DP-coloring）允许每条边分别指定一组禁止配对，每个颜色在同一条边上最多有一个禁止搭档。如果每个顶点都能给自己的颜色重新编号，使所有边恰好禁止所有同号对，称为**规范覆盖**。如果每条边的禁止配对都一一配满，称为**满覆盖**。满覆盖可能无法全局统一编号。

从完全图 $K_k$ 出发，反复将一个图的边 $xy$ 删去，把另一张图的一个顶点拆给 $x,y$，让原来每条关联边恰好归一端，且两端都分到边。这就是 Ore 拼接。由 $h$ 个初始完全图得到的图有 $n=1+(k-1)h$ 个顶点。

### 1. 少一种颜色时，什么时候有解

设 $k\ge3$，每点有 $q=k-1$ 个标签，令 $T=((k-2)!)^h$。定理 1 的下界对每组 $k,h$ 都存在取等的图和覆盖。

| 覆盖的条件 | 合法解数 | $k=4$ 时 |
| --- | ---: | ---: |
| 规范覆盖 | 0 | 0 |
| 至少一条边的禁止配对没有配满 | 至少 $T$ | 至少 $2^h$ |
| 满覆盖且非规范 | 至少 $2T$ | 至少 $2^{h+1}$ |

这说明每个 $k$-Ore 图都具有鲁棒 $k$-临界性（robust criticality）。取等指该图族内的最优统一下界，不表示每张图都能在任意边取等。

证明的关键是把原来的“端点能否共存”改为“每对端点有多少个延拓”。下界和误差都能用行列和为 1 的非负矩阵控制。

* **删边 P**。删去 $xy$，用 $F_{ab}$ 记录取 $x=a,y=b$ 的解数。存在双随机矩阵 $D$ 使 $F_{ab}\ge TD_{ab}$。每行、每列都有足够的解，正数位置支持一个完美匹配。
* **删点 Q\***。删去顶点 $z$，在每个邻点 $i$ 禁掉任意一个标签 $d_i$，令总解数为 $N(d)$。选定两个邻点 $i,j$ 后，同一个双随机矩阵对所有其余禁色同时成立，即 $N(d)\ge T(1-D_{d_i,d_j})$。这个同时性使多次拆分同一个顶点也能归纳。
* **合成**。拼接的总数为 $\sum_{a,b}F_{ab}W_{ab}$，其中 $W$ 是拆点侧的解数。把双随机矩阵分解成置换矩阵的凸组合，就能在一侧用虚拟边代替另一侧。若恰好删去公共顶点，设剩下的公共点取 $b$ 时，两侧归一化计数为 $f_b,g_b$。令 $s=\sum_b f_b\ge1$，$D_b=[1-g_b]_+$，$E_b=[1-s+f_b]_+$。由 $\sum_bD_b\le1$ 得

$$
\begin{aligned}
1-\sum_b f_bg_b &\le 1-s+\sum_bD_bf_b\\
&=(1-\sum_bD_b)(1-s)+\sum_bD_b(1-s+f_b)\\
&\le \sum_bD_b E_b.
\end{aligned}
$$

当选中的两个邻点分居两侧，最后一个和受两个双随机矩阵的乘积控制。英文稿第 3 至 5 节给出完全图基例、所有拼接情形、满覆盖的两倍系数和取等构造。

### 2. 颜色充足时，普通计数会高估多少

令 $P(G,m)$ 为普通 $m$ 色着色数，$P_{\mathrm{DP}}(G,m)$ 为所有 $m$ 折覆盖中的最少解数。固定 $k\ge4$，定理 2、定理 7 与推论 8 构造同一列最大度有界的 $k$-Ore 图，对全部整数 $m\ge k$ 同时满足

$$
\log\frac{P(G,m)}{P_{\mathrm{DP}}(G,m)}
=\Theta_k\left(\frac{n}{m^3}\right).
$$

这里的上下界常数只依赖 $k$。当 $k=4$ 时，构造保持平面性且最大度至多 4。固定 $m$ 时，最少解数与普通解数的比值随顶点数指数趋零。当 $m$ 比 $n^{1/3}$ 增长得更快，这个比值趋近 1。论证使用同一批图，两个方向的估计都在正文给出。

**一个可手算的例子。** 在 $K_4$ 的两条对角线上分别做两轮替换，保留四边形 $uvwzu$。删去 $uv$ 后，每个指定同色对有 75,264 种补全，每个异色对有 77,312 种。恢复普通边允许 12 个异色对，共 $12\times77,312=927,744$ 种。改为禁止 $v=u+1\bmod 4$ 时允许 4 个同色对和 8 个异色对，共 $4\times75,264+8\times77,312=919,552$ 种，少了 8,192 种。这个数是最小值的上界，未声称最优。

### 3. 回到 32 点边界问题

给每个核心顶点接一片私有叶子，只在叶子上预先指定普通颜色。全部叶子都预先指定为同一色，恰好是不能延拓的情形。少一个指定就可以延拓。所有真子集上的投影都允许任意取值，所以只对叶子建立低阶关系并取合取，无法精确表示这一限制。保留内部变量或辅助状态时不受这个结论约束。

取两条对边换成 Havel 准边的 16 点核心，$h=5$。再接 16 个叶子，完整叶子配色中有 $4^{16}-4=4,294,967,292$ 种可以延拓，每一种至少有 $2^5=32$ 个内部解。这个核心和上节计数例子的构造不同。这里讨论静态图约束，尚未证明几何分割流程是否会到达那些失败状态，也没有证明任意平面图的在线选色安全。

## 与既有文献的关系

[Bernshteyn 等](https://arxiv.org/abs/2408.04538v3)给出鲁棒临界性的定义及部分图族，包含两个初始团的情形。其问题 1.12 的否定方向已有[九点例子](https://github.com/FlareZ123/sniper/blob/3ef86fdc7ba4f42d30da38f364735a20d85b3fb5/problems/robust-critical-dp-enumeration/im-results/nine-vertex-enumerative-counterexample-agent22.md)与[团连接研究稿](https://aixiv.online/abs/2612.04415)。本稿研究的是任意深度 Ore 拼接的精确正下界，以及稀疏极值类中同时控制图阶和颜色数的双边估计。文献检索不能证明优先权。正文列出十项可核查来源。

## Reproduction

The manuscript is self-contained. From the repository root, run the following commands in a clean checkout. Use CPython 3.12 for matching the archived random sample and a LaTeX distribution with TikZ, Latin Modern and microtype for the paper.

```sh
python research/ore/verification/replay.py
pdflatex -interaction=nonstopmode -halt-on-error research/ore/ore.tex
pdflatex -interaction=nonstopmode -halt-on-error research/ore/ore.tex
```

The replay uses temporary copies, checks declared inputs and compares all four receipts with the archived JSON. It leaves the originals intact. A timeout or mismatch stops the check. The core checks are self-contained and import no geometric solver.

| Check | Scope | Receipt |
| --- | --- | --- |
| Full graph, deletion and split | 114,932 normalized cases on five inputs, plus 370 diagnostic cases | [census.json](../../outputs/ore/census.json) |
| Independent Moser search | All 7,776 normalized full covers, entire histogram compared | [crosscheck.json](../../outputs/ore/crosscheck.json) |
| Simultaneous forbidden vectors | 17,733,276 cover–vector pairs on deleted subgraphs of three inputs | [deficits.result.json](../../outputs/ore/deficits.result.json) |
| Sixteen-vertex count | Three direct searches with the distinguished edge absent, ordinary and shifted | [four.json](../../outputs/ore/four.json) |

The results concern the stated graph classes. The programs check finite instances only. No journal submission or proof of the Four-Color Theorem is claimed.
