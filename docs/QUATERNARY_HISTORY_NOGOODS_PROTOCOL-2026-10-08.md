# 真实历史前提与二元禁配传播：预声明接入检验

日期：2026-10-08。研究发起思路属于 Qinzi27。冻结旧 320 项来源，另立历史
适配和关系传播版本。此轮检验真实归档状态中的前提来源、禁配及新增传播；
不将归档前缀复查表述为已经运行了新的完整低色算法。

## 数学目的和版本边界

10 月 4 日 v1 只接受原始接触约束与显式前提，不能直接信任外部 states/EQ/NEQ。
真实生产阶段却可能已经含有学习的同名／异名关系、被反证候选的删除，以及
实际提交的颜色。因此新版本须先证明这些前提如何产生，才能继续安全学习。

设 G 为原始真实面邻接约束，S 为初始锚点与当前前缀的实际提交。已核验的
EQ/NEQ 学习和失败试探删除不能排除 E_G(S) 中的合法赋值；实际提交则明确改变 S。
若在该状态下两个临时取值共同引起结构冲突，就得到相对于 S 的二元禁配。
两个临时取值在导出禁配时解除，不能导入真实提交列表。

禁配加入关系矩阵后，再执行关系合成闭包：

    R_ij <- R_ij ∩ (R_ik compose R_kj)。

任一完整合法赋值在中间变量 k 上的颜色就是存在性见证，因此该操作保留完整
合法赋值。必须包括重复索引，候选域从对角关系读取。非空固定点仍不等于已有
完整配色，结构试探没有冲突也只能记为 inconclusive。

新增文件：`quaternary_history_nogoods.py`、`quaternary_nogood_closure.py`、
`validate_quaternary_history_nogoods.py` 及三个对应测试文件，均在 scripts/ 或
tests/ 中；加本协议共七项新来源，正式清单共 327 项。旧 320 项不得改字节。

## 历史前提与独立核查

先从完整旧归档核查原始输入、几何适配、EQ/NEQ 证书、每个传播阶段、提交／拒绝
的输入变化，以及既有低色与选面调度。核查使用现有独立证书重放函数，不调用
完整生产器、传播检测器或 exact oracle。几何构建及调度 helper 仍与旧实现共享，
这个边界要在结果中说明。

从已核证历史截取前 event_count 个事件及相应阶段，形成独立前缀。归档中的
成功试探可以成为持久阶段，被拒绝的试探不可以。后续试探接口只接收这个前缀，
不接收未来事件和未来颜色。资源字段重建为截止该前缀的有界停止记录，用于
一致性核查，不能说这是新执行的一次生产运行；原始归档引用另行绑定。

实际提交由前缀 commit 事件重建。失败试探只能形成有证明的候选限制。完整
原图、前缀、阶段输入／输出、几何与角色分栏都绑定在作用域中，复用要求全文
精确相等，哈希不代替全文。此版本每阶段重新绑定，不实施跨承诺继承。

几何／适配对象允许有限浮点坐标；颜色、阶段索引、数学掩码与计数必须是字面
整数，拒绝 bool 和 float 冒充整数。严格比较保留 JSON 类型差别，拒绝 NaN/Inf。

新关系闭包的独立 checker 用文字颜色对集合计算合成／转置，重放全部删除，
不调用被测 compose、transpose 或 relation_closure 来验证自身。未冲突时检查
全部三元组的固定点；冲突后不允许追加删除。不把工作队列 revisions 当成精确
重演的计时证据，只检查其类型与合理下界。

## 冻结的真实输入选择

来源：`outputs/quaternary-triangle-saturation-manifest-2026-10-01.json.gz`、
对应完整 report 及其各 checkpoint。使用输入、几何和生产轨迹字段；旧 oracle
支持分类、负例目录和 gap 诊断结果均不参与本轮选图、选阶段或选色对。

按原 manifest 顺序，取最早六个 geometry 准入、且最多 12 侧的记录，消费每条
记录的全部 triangle-saturation 场景。只读清单得到 source index 为
4、6、7、9、10、11，分别 key 前缀为：

    449307f20d34  81dd13870646  716980ae4b35
    a329ac11ea6b  b3efb8c9c80d  1c5f9fb39fab

这些图均为 11 侧，属于相关归档变体，明确为开发接入回放，不是未见图族盲测。
两场景为 one-bounded-anchor（7 个事件）与 legacy-frame-anchors（6 个事件）。
每场景取去重后的事件数 [0, floor(n/2), n]：共 12 个原运行、36 个前缀，
12 个为终态，24 个仍有未定域。几何侧身份与对偶邻接由适配核查，不能只将
抽象图宣称为具有合法几何历史。

每个前缀从当前域与当前几何调度重新得到“下一个选面”，不读取未来事件的
选面作为算法输入。仅试探与此面关联、两端均未定且当前矩阵允许的色对。
顺序按当前选面颜色递增、另一面的输入索引、另一面颜色递增排列，最多取前
32 项。所有选中项都做结构试探，不根据 oracle 分类筛选。不试探的组合保留为
未检验；终态没有候选。此上限用于控制接入成本，不声称覆盖旧 1,846 项障碍。

prepare 保存完整记录／阶段清单、输入文件及分片 SHA256、327 来源、资源与
策略。若实际重建清单不等于上述范围，停止并定位差异，不静默换成成功输入。
本轮没有随机数（random_seed=null），也不计算抽样成功概率。

## 正式执行与离线证明

全项目 unittest 和 `scripts/validate.py` 通过后，才运行正式新试探。先完成全部
36 个前缀的证据绑定、目标生成、结构试探及禁配闭包，保存完整分片和 producer
index，再启动离线 oracle。所有 oracle 回答禁止回填生产选择、传播或救援。

离线输入仅为原始 separator 两端异名、初始化锚点及前缀真实 commit；不包含
派生域、EQ/NEQ 或正在核查的禁配。先检查基础 E_G(S) 非空，再针对从旧基础
矩阵到新闭包的每个新增二元删除及单候选删除，独立求解带相应假设的原始问题。
只有经独立证书核验的 UNSAT 才证明该删除安全；SAT 保存为误删反例，unknown
或资源耗尽单列为未完成核验，不能算通过。基础 SAT 见证也须在新结果中保留。

可以离线对照旧归档下一条取值是否仍被新结果允许，但不能把这种对照当成新
生产流程的实际提交，也不能将后续旧答案用于当前目标选择。没有新提交时，
新流程完整完成率和逐步可延拓结论均不成立。

保存 check 重新绑定来源、前缀、目标覆盖、结构证书、矩阵闭包与全部统计，
核查保存的精确证书；不重新运行生产器或 solve_exact。check 的通过与有限
scope 数据质量、所有必需精确结果是否已完成分别报告，不能只相信 passed 标签。

## 资源与文件

- 单 worker；每图 ≤12 侧，实际本清单均11侧。
- 每前缀最多32条件试探；36前缀理论上限1152，12终态为空，实际至多768。
- exact oracle 的 node_limit 固定200000；超限为 unknown。
- 每前缀软上限1200秒、run整体软上限3600秒；在调用边界检查，不声称能抢占
  单个正在执行的 Python 调用。中断／超时／错误均保留已生成材料并标未完成。
- 输出拒绝覆盖；重试另用新文件名，旧报告、原画稿和冻结来源全部保留。

```powershell
python -X utf8 scripts/validate_quaternary_history_nogoods.py prepare --output outputs/quaternary-history-nogoods-manifest-2026-10-08.json.gz
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-history-nogoods-2026-10-08.json
python -X utf8 scripts/validate_quaternary_history_nogoods.py run --manifest outputs/quaternary-history-nogoods-manifest-2026-10-08.json.gz --output outputs/quaternary-history-nogoods-2026-10-08.json.gz
python -X utf8 scripts/validate_quaternary_history_nogoods.py check --manifest outputs/quaternary-history-nogoods-manifest-2026-10-08.json.gz --report outputs/quaternary-history-nogoods-2026-10-08.json.gz --output outputs/quaternary-history-nogoods-check-2026-10-08.json
```

必要负控包括：被拒试探或未来提交泄漏、篡改 EQ/NEQ／域、角色切换、bool/float
索引、伪造冲突、漏探测、漏／多删转置位、错误固定点、冲突后继续、重复记录、
调用方对象变异，以及让 checker 的 producer／oracle 调用立即报错。

小图规则层可补充回放 10 月 4 日 243 个冻结原始作用域，将已有结构禁配接入
新闭包并独立穷举保留性；这类补充须单列来源、代码哈希与调用，不与36个真实
前缀或新收益合计。不能把已知五角双锥同名关系重新认作数学发现。

下一阶段只有在该前提适配与闭包可靠后，才另冻新生产策略、未参与开发的合法
输入与历史，检验完整低色路径。当前阶段不作一般完备性、四色证明、性能优势
或文献原创性主张。
