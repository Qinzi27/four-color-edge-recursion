# 八面体核心和私有叶的实图 · 2026-12-23

**Geometry only.** One fixed plane map, its 28 ordered drawing prefixes,
including the empty frame, and an exact labelled simple dual. No coloring,
oracle, previous names, sampling, seeds, or symmetry reduction. This verifies
geometric realizability for one construction, with no claim about the
reachability or extendibility of a particular coloring policy.

## 固定输入和手算

使用屏幕坐标和原有 900 × 600 矩形框，线段方向依次取为

1. 外矩形 A=(160,70)、B=(740,70)、C=(740,530)、D=(160,530)，沿 ABCDA 画四笔。
2. 内矩形 E=(320,190)、F=(580,190)、G=(580,410)、H=(320,410)，沿 EFGHE 画四笔。
3. 顺次画 AE、BF、CG、DH。两圈和四条连线给出立方体图的平面嵌入。两圈外侧和内侧分别对应核心面 r 和 h，环带上、右、下、左依次对应 a、b、c、d。
4. 在 a、b、c、d、h 内依次以 (450,130)、(660,268)、(470,472)、(235,340)、(460,310) 为参考点。对每点 (x,y)，顺次连接 (x−12,y−9)、(x+12,y−9)、(x,y+12)，再回到首点。新三角形围出的面命名 p_a、p_b、p_c、p_d、p_h。框外面为 p_r。

总笔数为 4+4+4+5×3=27。两个矩形的最后一笔各增加一面。第九笔 AE 只连接两分量，是两侧同面的原图桥，不增加面。BF、CG、DH 各增加一面。第 12 笔后共 7 面，此后每个小三角形仅第三笔分面。含框的原图末态 V=4+8+15=27，E=4+12+15=31，分量数 C=1+1+5=7，因此 F=31−27+7+1=12。原始共边关系中有 4 条外圈边、4 条内圈边和 4 条辐条，对应八面体核心的 12 对区域邻接。三部为 {r,h}、{a,c}、{b,d}。加六对私有叶邻接后共 18 对。

## 预声明核查

- 用独占新建的清单固定全部输入、方向、大小、来源及运行预算。清单记录原始文件字节的 SHA-256，输入按 UTF-8 紧凑 JSON 排序编码。核查前比较清单，另用清单文件本身的字节哈希绑定报告。
- 对全部原始线段及框作整数叉积核查，排除共端点以外的交叉和重叠。对 0 到 27 笔的每个前缀，用原始线段计数和欧拉公式独立预判面数，另查以上手算的分面顺序。只运行一次现有 Node 几何批导出，逐项经几何适配和独立审计。适配和审计共用 Node 平面化输入及母线分组。整数检查和连通分量计数复用前轮几何脚本，不调用传播器。
- 在第九笔核查原图桥的相同两侧。末态用框和小三角形各自的共边面标识建立双射，逐条对照 18 对预期邻接和 12 条核心线段的具体两侧。核查首框边方向、每条内母线未定层级和端点纵坐标极值。虚拟边、点接触和同面边不增加异色约束。
- 单进程。Node 批导出限 60 秒，整体验证软限 180 秒，沿用现有引擎上限。证据矛盾记失败，超时、资源或工具问题记未完成。所有文件独占新建。失败后保留原件并使用新文件名。几何前缀不算作着色轨迹。

从仓库根目录复算时使用新的清单和报告名。

```sh
python scripts/octahedron_drawing.py --prepare outputs/octahedron-drawing-2026-12-23.plan.json
python scripts/octahedron_drawing.py --verify outputs/octahedron-drawing-2026-12-23.plan.json --output outputs/octahedron-drawing-2026-12-23.json
```
