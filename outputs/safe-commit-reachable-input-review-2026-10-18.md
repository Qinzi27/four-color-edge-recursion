# 落色保解：既有可达状态与合法几何输入审查（2026-10-18）

本文件是只读档案审查的记录，没有运行新配色生产器、精确搜索或新几何导出。
它不报告当前算法的新失败。审查对象为当前 `quaternary-nogood-initial-pair-ablation-v1`
及它沿用的三角饱和条件传播规则；旧失败必须保留版本与调度范围。

## 已知失败与当前版的关系

1. 2026-09-22 的十顶点抽象顺序例，仅给 Z=1，旧
   `quaternary-low-color-conditional-propagation-v1` 按输入顺序
   Z,P,Q,X,A,B,C,D,E,Y 实际提交 P1,Q2,X3,A1，第四次提交使完整解数 6→0。
   原图是 K5−AE 的三角双锥，加 K4(P,Q,X,Y)、AX、AY、EZ。
   这是真实旧算法可达状态，不是只手工给外部候选域；但它是抽象 input-order
   调度反例，不是几何 mother-peer 调度反例。
2. 2026-09-23 的共同三角形 EQ 规则已在同一原始输入上提前推出 A=E=2，
   修复该例。当前版包含这层规则，因此不可把旧失败直接作为当前反例。
3. 2026-09-29 的 19 面几何图有 11 个无联合支持但当时条件传播未决的色对。
   它们都是单锚初态的双假设，且均不是实际下一选择；单个端点分别可延拓。
   奇轮、条件菱形和三角饱和规则随后依次补齐，2026-10-01 已反证全部 1,814
   个旧坏色对。因此不能把其中任何一项当作当前已存在的错误提交。
4. 2026-10-03 三角饱和版保存的 975 场景、5,042 个持久状态中，60,777 个未定
   单候选全部有完整支持；695,575 个矩阵允许色对中有 1,846 个无联合支持，
   但全部被当前条件传播反证。这里证明的是已保存路径的有限支持事实；它不
   证明更换调度、加入其他合法图或任意预着色后的安全性。
5. 2026-10-18 的 84 个网格回归图与 2 个已知控制场景，当前 on/off 版本没有
   首次可延拓性丢失。这批输入不包括下面的 19 面图。

## 最值得追加重放的已知困难合法几何

只用准备清单中的原始图、几何及声明锚点，避免读取保存配色作为新生产输入：

- 清单：`outputs/quaternary-triangle-saturation-manifest-2026-10-01.json.gz`
- 清单 SHA-256：`42efe8132396a15fbaf945379428ff0330f3a37199299327668c8700763e1f52`
- 记录：`records[44]`
- 图 key：`8070783fd68de9a9dd22c6d4c8831a55c330290f4a30e2e9c8f6edb70af66132`
- 原始绘图：`records[44].original.document`；900×600 框，17 笔原始线段。
- 几何：`records[44].export.geometry`；19 面含外面、55 条真实原图原子边、
  51 对真实区域邻接、1 连通分量、无虚拟边，已有独立几何审计通过。
- 保存几何 SHA-256：`3e067e83428342a439e8b59cb6375252dfcb9223dd56fe4de18080559b97348c`
- 场景：`one-bounded-anchor` 为 S1=1；`legacy-frame-anchors` 为 S0=1,S1=2。
- 适配：对同一保存 geometry 调用 `adapt_exported_geometry(geometry, anchors=...,
  drawing=source.original.document)`，再 `audit_geometry`；不删除 geometry 以切换
  为输入编号调度，也不借用先前 producer 的状态或推导限制。
- 当前生产：`solve_ablation(raw, geometry=geometry, adapted=adapted, step_limit=44,
  mode='off'/'on')`；沿用零决策初始化、cap32 和原母线选择。

旧配色仅供结果比较的独立出处（不能输入新的生产器）：
`outputs/quaternary-triangle-saturation-2026-10-01-checkpoints/044-8070783fd68d.json.gz`，
SHA-256 `26b747e4d59a38c39242f0111afda6b95620e25e0dbb8a1356c9233d549365ff`。

## 提议的固定追加实验，尚未执行

仅上述一个图的两种声明初始化、两种模式，共 4 次完整运行；输入不按新 oracle
结果筛选。链预算 44（另计首次事件），on 初态最多 32 个 pair，精确查询上限
200,000 节点；每场景结构与离线阶段各 1,200 秒软预算，整体 7,200 秒软预算。
先冻结输入、来源和顺序，按单锚 off→on、双锚 on→off 运行并保存所有完整结构
输出，再检查原始真实边与实际承诺下的每个前缀。未知或超限单列，不当作失败
或成功。该图是已知困难开发回归，不是盲测、不增加独立图族的数量。

当前最有价值的理论缺口仍是单文字试探后的全局兼容性：存活的局部域和二元
关系，并不自动给出一个满足全部关系的完整解。这里没有把这个一般逻辑缺口
误报成当前几何调度的反例。新的实证首错必须来自完整实际链，保存承诺前 SAT
见证、承诺后精确 UNSAT 证据，并确认第一次 SAT→UNSAT，而非稍后冲突位置。

## 本次实际读取的项目证据

- `docs/QUATERNARY_REACHABILITY_RESULTS-2026-09-22.md`
- `docs/QUATERNARY_TRIANGLE_EQ_RESULTS-2026-09-23.md`
- `docs/QUATERNARY_LOGICAL_NEQ_PAIR_SCAN_RESULTS-2026-09-29.md`
- `docs/QUATERNARY_TRIANGLE_SATURATION_RESULTS-2026-10-01.md`
- `docs/QUATERNARY_TRIANGLE_SATURATION_SUPPORT_RESULTS-2026-10-03.md`
- `scripts/quaternary_nogood_ablation.py`
- `scripts/validate_quaternary_nogood_ablation.py`
- `scripts/quaternary_low_color.py`

没有改动旧冻结源码、旧清单、旧结果或算法默认值。
