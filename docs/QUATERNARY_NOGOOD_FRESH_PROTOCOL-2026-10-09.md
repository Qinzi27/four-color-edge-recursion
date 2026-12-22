# 从原始几何重新开始的禁配流程：预声明有限检验

日期：2026-10-09。研究发起思路属于 Qinzi27。

本轮固定现有数学规则，检查新声明合法构造输入上的完整实际路径，重点找
第一次“结构未反证，却提交了不可延拓颜色”。与从旧配色前缀继续不同，本轮
初始化、首次决定和后续决定都重新生产；精确求解器不参与选色或失败救援。

## 冻结与声明范围

旧 continuous-chain manifest 的 341 项来源逐字节保留，新增下列八个 Python
文件及本协议，共 350 项正式来源。开发夹具与正式批次分开；正式运行前绑定
全部源码、输入、几何、适配及比较档案的 SHA256。结果文档与 NEXT_STEP 不属
数学来源。输出拒绝覆盖，若需重跑另用唯一名称并保留失败产物。

- `scripts/quaternary_nogood_fresh_inputs.py` 及对应测试；
- `scripts/quaternary_nogood_fresh.py` 及对应测试；
- `scripts/check_quaternary_nogood_fresh.py` 及对应测试；
- `scripts/validate_quaternary_nogood_fresh.py` 及对应测试。

有限对象：900×600 框内用三次单面切割形成 2×2 网格。顺序为 x=450 全高
竖线、y=300 左半横线、y=300 右半横线。四格按从上到下、从左到右排列，
每格恰选“无对角线、左上到右下、左下到右上”三种之一；选择码 0..80，
格 i 取 floor(code/3**i) mod 3。按固定格序插入非零对角线。

共 3**4=81 种终态、81 条代表构造历史、540 个前缀引用。合并相同 stroke
输入后，共 84 张绘图：81 个含完整基础网格的状态与三个共同早期前缀。
每次线段内部只在一个当前面内，端点在该面边界，每格最多一条对角线；
预期全局面数为 2+已插入线段数，范围 2–9，最大原始线段数 7。

原始绘图保留合法插入顺序；去重键仅忽略线段方向／顺序，保留分段区别。
这不是图同构去重，也没有枚举所有插入顺序、所有平面图或一般状态空间。
没有随机种子。各历史及其前缀相关，不能当作独立样本或普遍成功概率。
每张图重新固定“第一个非外面”颜色为 1，其余未知；没有跨构造前缀继承
旧颜色。固定一个颜色代表颜色置换，不代表穷举任意预着色或编号排列。

输入生成不作配色、传播或 oracle 查询。prepare 调用现成 geometry-only
Node 导出，独立几何审计重建旋转／面／共边，并检查预期面数；面 ID、颜色、
primal 边、dual 邻接及母线保持区分。桥两侧同面不产生异名，点接触不产生
共边。全部 84 项保留；导出、适配或审计失败另列 input_error，不筛去且不
算通过。预检允许几何检查，不运行正式配色来挑选或调整这些输入。

精确旧输入重叠比较限定生成器 `PRIOR_PATHS` 中四个指定档案；绑定档案字节，
从真实 frame/strokes 文档读键，或使用已在完整绘图档案核对的历史键。
记录每档可核对的键数、交集和本批新键。该范围不等于所有历史文件检索，
新 stroke 键也不说明新拓扑或新数学家族。重叠输入照常保留作对照。

## 完整生产和独立结构审计

`solve_fresh_nogood` 仅接收 raw 共边、原始锚点及已审几何，不接收派生
states／EQ／NEQ。用旧 triangle-saturation 初始化器，显式令 decision_limit
和 probe_limit 都为 0；只产生初始化规则证据和一个 main phase，零事件、
零主动承诺、零临时假设。scope 必须绑定整个零事件 envelope，不能截取一份
已经运行过未来选色的归档来冒充新初始化。

对未定初态，沿用冻结的几何选面和优先低色调度，在当前选面涉及的合法
候选对中按“选面颜色、另一侧编号、另一颜色”顺序最多试探 32 对；保存
全部试探及顺序。只有已获结构反证的 learned 项进入禁配闭包，inconclusive
仍是未查明，不能当作 SAT 或可延拓证明。每个试探都基于同一初始化 base。

完整闭包先执行一个 fresh first_step，再执行旧连续链。首次决定是本轮新
决定，必须纳入事件、成本和可延拓统计；不能因它是 chain 的 seed 而漏掉。
后续状态沿用完整二元关系与实际承诺，commit 增加真实文字；reject 从其
前驱重建补集，不能继承失败试探的临时假设。每个事件候选 mass 严格减少，
矩阵不扩张。每图 chain 预算 36，另有首次决定至多 1 次；预算终止未解
记未完成，而非成功。强制有界终止不推出成功终止或一般完备性。

初始 conflict 保留初始化证据，selection 为空，probes=[]，closure、first_step
及 chain 为 null，仍接受独立 raw oracle 检查。初始 solved 使用空试探、
terminal first_step 和零事件 chain；不能伪报发生过新提交。

fresh checker 不导入新的 fresh 生产器。复用的旧审计模块可能包含或传递
导入生产函数，但证据重放不调用生产函数、传播器或精确搜索。它全文绑定 raw、
geometry／adapter、零预算初始化、独立重建的完整候选对顺序、每项试探、
严格 learned 子集、闭包、first_step 和 chain。旧独立证书 checker 逐层重放
规则；哈希或 passed 标签不代替证据。几何解析、调度约定及部分编码 helper
仍共享冻结代码，不能声称所有层完全独立实现。

## 离线规则可靠性与逐步可延拓

全部 84 项结构输出或明确失败记录及完整 producer index 保存后，才开始
任何新精确查询。oracle 只使用 raw separator、初始化锚点、累计真实承诺
及查询所明确增加的文字；不得输入派生 states／EQ／NEQ、禁配或目标解。

离线义务按以下三段保存，去重仍保留各阶段完整标签与原始查询索引：

1. raw 初始化 E_G(anchors) 的 SAT 检查。用未经传播的原始共边／锚点矩阵
   作基线，检查它到 base.outcome 的所有新增一元／无向二元删除。这样不能
   以已经错误删减的初始化作为后续审计起点而漏掉初始化错误。
2. first_step：初始闭包、首次决定的 before／trial／after；reject 试探需要
   原始前提下 UNSAT。该阶段不能被后续 chain 的 reused_seed 统计掩盖。
3. chain：完整 initial 及每个新事件 before／trial／after；删除比较以即时
   前驱矩阵为基线，按真实或明确临时文字过滤。所有 actual prefix 的 SAT
   见证必须保留在完整矩阵内，不能只检查候选域。

同图按完整锚点及文字前提去重精确查询；不同图不能跨图复用证据。初始化、
首步及后续链分别标记。相邻 after／before 及 commit 的 trial／after 重复
义务不算独立增益。若发现 SAT→UNSAT，依时间顺序优先记录首步，再记录
链中事件，保存之前完整见证、当前选择、候选域和之后无解证书。

初始化 conflict 若 raw SAT，记录错误冲突；若 raw UNSAT，记录不合法初始
承诺，而非本算法成功。unknown、超限、缺证据及未执行均不算无解或通过。
`prefix_audit_passed`、实际完成配色、整轮产物完整保存分别统计。完整流程
通过仍只支持本批固定输入和版本，不是四色定理的新证明。

逐事件另比较相同投影域／文字前提下 structural_outcome 与联合闭包的完整
矩阵和候选域，报告额外一元／二元删除及拒绝。该同条件局部比较不等于从
原始输入重跑不带禁配的完整消融，不能据此称整体速度或推理能力提高。

若找到新失败，先保存原始输入和可重放证据，再另作保留合法构造的缩减。
不得修规则后覆盖或拼接本冻结批次结果。若仍无失败／无额外增益，应明确
报告范围，并据可达结构缺口选下一次实验，而非仅累计通过数。

## 资源、测试与运行

单 worker，每图结构阶段及离线阶段分别软限 1200 秒，整轮软限 3600 秒；
每次 exact 搜索 node_limit=200000。调用边界检查软时限，不抢占单次调用。
每图最多 32 个初始组合探测、1 次首步和 36 次后续试探；本批上界分别
2688 个组合及 3108 个决定事件，不把上界说成实际工作量。

开发测试覆盖离散对象的完整覆盖、合法坐标顺序、零未来初始化、首步计数、
初始冲突／完整解分支、严格对象绑定、漏掉／重排 probe、保存证据篡改、
oracle 前提污染、unknown、未完成、禁用生产器后重放。小型抽象夹具的
穷举保解与正式几何结果分别报告，不冒称完整图族穷举。

正式 run 前执行 `python -m unittest discover -s tests -v` 和
`python scripts/validate.py --output UNIQUE`。旧硬链接测试仅使用本次获准
执行权限及进程内 TEMP/TMP，不改旧测试或系统配置。命令入口为：

```text
python -X utf8 scripts/validate_quaternary_nogood_fresh.py prepare --manifest UNIQUE.json.gz
python -X utf8 scripts/validate_quaternary_nogood_fresh.py run --manifest UNIQUE.json.gz --output UNIQUE.json.gz
python -X utf8 scripts/validate_quaternary_nogood_fresh.py check --manifest UNIQUE.json.gz --report UNIQUE.json.gz --output UNIQUE.json
```

命令参数以实际入口帮助为准。saved check 全文重核来源／输入、全部生产
证据、保存的精确证书、义务覆盖与统计；0 次生产器及 exact 搜索重跑。
记录命令耗时与内部阶段耗时，未做同任务对照时不跨轮声称提速。
