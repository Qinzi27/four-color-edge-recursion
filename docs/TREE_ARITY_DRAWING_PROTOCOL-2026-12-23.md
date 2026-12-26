# 树形高元接口的静态核查 / Static leaf projections for three trees

只验证三张图、三条确定笔序的几何，以及三张末图的全解投影。无随机性，无策略决策。逐阶段执行 python scripts/tree_arity_drawing.py，依次附加 prepare、geometry、check。复跑时三个阶段统一附加 --stem outputs/新名称，不覆盖旧档。每阶段软限 180 秒，每次几何子进程 60 秒，逐图 DFS 至多 2,000,000 个节点。超限或未封存不作通过或无解处理。prepare 散列来源和每个前缀。

## 几何 / Geometry

对 \(m=1,2,3\)，在 900 × 600 框内先按 \(i=1,\ldots,m\) 画矩形
\([50i,900-50i]\times[60i,600-60i]\)。再逐层按横坐标递增顺序画小矩形
\([x,x+40]\times[60i+15,60i+45]\)，其中 \(x=230,420\)，最后一层追加 \(x=610\)。一律从屏幕左上角向右开始顺时针四笔。所有小矩形均严格位于相应大矩形内、下一大矩形上方，同层互不相交。未闭合的一至三边均为原图桥，不增面。

含空框按历史保留 \(4(3m+1)+1=17,29,41\) 个前缀，不去重。冻结导出器仅做几何。逐笔比对原始线段关系、顶点数、边数、分支数、欧拉面数及锚点。每个闭环分隔已知母面与一个新面。对每笔查实际两侧，末图检查原始分隔清单与手列对偶边完全相同，无多余邻接。固定 \(p_r=\mathrm{S0}\) 色 1，\(r=\mathrm{S1}\) 色 2。预期简单对偶为 \(p_rr,rv_1,v_iv_{i+1}\) 与各层私叶边。每个 \(v_i\) 在含锚点的简单对偶中度为 4。

## 末图全解 / Final projections

几何档封存后另启进程重验。只用原始异面共边和两锚点，按面序对最多 10 个自由面枚举四色，已赋邻面同色才剪枝，不按颜色对称约简。树上每个自由面只需避开父色，预期共 \(3^{3m+1}\) 个完整着色。按画叶顺序投影至 \(k=2m+1\) 个叶，逐一比较全部 \(4^k\) 个词。预期恰 \(6^m\) 个词不可延拓。从根的父色 2 起，每层把除当前父色外的三个颜色全排列分给两个私叶和下一内部点，最后一层分给三个私叶，递归产生预期禁词，与穷举差集核对。再逐坐标删去一叶，分别要求出现全部 \(4^{k-1}\) 种词。任意真子集均包含在某个少一叶的集合内，对缺位任意补色即知也可延拓。

All 87 prefixes retain their history labels. Check the exact geometry before enumerating complete assignments from raw inequalities alone. Compare the absent leaf words with the recursive permutation construction, and check every one-coordinate deletion exhaustively. This covers every proper subset by projection. These finite checks assess static feasibility only.
