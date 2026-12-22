# 完整比较器接入：真实工作流单次对照预声明

日期：2026-10-04。版本：`quaternary-workflow-compare-v1`。

## 目标与改动

上一轮已保存对象的比较试验获得约60%的局部耗时下降。本轮将同一比较器
接入真实算法返回之后，观察整条验证流程成本，不将局部比例当作整轮收益。

新增`scripts/validate_quaternary_workflow_compare.py`及对应测试和本协议，
共3项；旧312项冻结来源逐字节保留，新清单共315项。原算法、低色优先、
条件作用域及所有数学推理保持原样。新入口显式选择模式，不修改旧模块全局。

- `legacy`：沿用旧expected hash及`cost.compare_hash`，每次检查完整返回。
- `canonical`：在每个四调用组内构造一次`FrozenJSONExpectation`，每个实际
  算法返回单独编码、比较完整字节并计算旧格式hash。expected构造在计时内。
- 只改配对结果比较；规则回归、归档上下文、在线核查、压缩、完整证据写盘、
  最终原`owned.check`保持。原paired函数的算法调用次序和首份new结果保留
  方式保持，没有跨组缓存、并行化或复制策略变更。

快照只隔离expected/actual结果证据，context沿用旧引用语义。比较器支持域及
失配机制见[局部协议](QUATERNARY_CANONICAL_COMPARE_PROTOCOL-2026-10-04.md)。
成功不能只依据hash相等；失配保留完整差异与当前失败阶段。

## 固定范围、顺序及资源

直接绑定8个文件：上一轮canonical manifest、report、check、独立receipt及
计时标签说明5件，另加owned manifest、report、check 3件。核查旧完整等价
receipt、继承来源及归档引用hash；不修改旧更正说明或已测量时长。

沿用537图记录、488准入、975生产场景、1846条件及6120声明规则；49项旧排除
保留（12导出错误、37几何审计错误）。沿用全部图、构造历史、场景、种子、
decision/probe limit及规则批大小，没有新增抽样或将历史前缀当独立图族。

**冻结计划是legacy完整运行一次，然后canonical完整运行一次。** 每次均
使用全清单；算法内部每项两轮AB/BA仍保留，但它们不算工作流层两轮重复。
该设计是单次探索性完整流程对照，不能排除顺序、缓存、系统负载及热状态
影响，不据此声称稳定、普遍或显著的整体提速。不根据结果方向事后增删重复；
需要重复稳定性时另立有反向顺序的实验协议。

每模式为11284个生产/条件算法调用加12240个规则算法调用，合计23524次；
两模式总47048次。比较的是每次真实返回，不重复利用旧保存actual冒充求解。
精确求解器（oracle）搜索为0；旧证据只用于离线核验，不提供求解颜色或救援。

单worker，无profile、额外warmup或work_log；正式测量期间不并行本任务其他
CPU实验或全量复核。每次新建输出目录，禁止覆盖和续跑。保留已写分片及
可捕获异常的失败证据；外部终止不保证异常receipt，未完成不记作通过。
资源限制沿用旧算法；本轮计划只有两次全流程，不进行无限重试。

## 相同计时口径

两模式使用同一入口和`TimerLedger`的非嵌套整数纳秒区间。阶段标签保持，
`paired_expected_hash`在canonical模式包含完整快照构造及其hash；
`paired_compare_hash`包含该模式完整比较与actual hash。它们不再只字面表示
一个hash操作。记录组构造、每次真实算法调用、比较、在线核查、读写与保存检查。

外层墙钟包括入口绑定、主循环、完整证据写入、一次原保存检查及结束绑定；
不含进程启动/import、prepare、全项目测试、封存后的账本物化、外层receipt
组装/自检/写盘、后续额外check、compare与独立复核。主循环另列同口径边界。
不把内层算法秒数叠加至外层区间，不把归档上下文或在线核查统称纯I/O。

时钟分层明确：新manifest及外层receipt以`perf_counter_ns`标记工作流时钟，
另声明算法调用的内层秒表为`perf_counter`。owned格式完整证据保留原环境及
字段结构，以满足冻结checker；它的`old_seconds/new_seconds`确实由后者测量。
不为修正外层标签而改写旧checker或旧manifest。

记录两流程UTC开始/完成时间，核对legacy结束不晚于canonical开始；它们
只辅助绑定本轮计划次序，不能作为历史时钟真实性证明。每组及整轮时长
仅依据保存记录复核算术，不声称独立重测了历史时钟。

分别报告各模式的外层墙钟、主循环、期望准备/完整比较、算法、在线检查、
保存检查和写盘等阶段，再给本轮单次比值。不使用上一轮1164秒作本轮基线。
规范字节在求解期间驻留可能影响分配与算法阶段时间，不能把所有差额都归于
纯JSON编码，亦不把机器波动解释为数学方法进步。

## 证据与验收

冻结前先做合成专项测试：两模式所有非时间字段等于旧runner、AB/BA、四次
actual独立检查和一次组内快照、第一new返回对象保留、完整失配证据、模式/
环境/来源/输入篡改拒绝、拒绝覆盖、真实旧保存checker通过。保存check封禁
新比较器、算法及oracle，确认它只处理保存文件。

冻结后执行项目要求的全unittest及综合validate，通过后按固定计划串行运行。
每模式保留537个图分片和48个规则分片、完整paired report、原saved-check及
新外层时钟receipt。计时内的原保存检查通过后，再执行额外保存check。
汇总比较绑定两个receipt及各自check，检查同manifest、计时口径、模式、次序
和环境。后补独立stdlib脚本位于315项来源之外，不导入项目模块；逐件核查
字节hash、完整非时间结果、输入身份、调用hash、覆盖及阶段/总时间算术。

先前规则soundness和实际提交安全证据仍来自原有限验证及完整等价链。本轮
不新增一般可延拓性、结构覆盖或完备性结论；旧1846项联合障碍的解释不变。

## 执行入口

以下文件名用于本轮；复跑必须选择全新名称。`validate.py`可覆盖指定文件，
执行前应确认目标不存在。其余新入口也应拒绝覆盖。

```powershell
python -X utf8 scripts/validate_quaternary_workflow_compare.py prepare --manifest outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-quaternary-workflow-compare-2026-10-04.json
python -X utf8 scripts/validate_quaternary_workflow_compare.py run --manifest outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz --mode legacy --output outputs/quaternary-workflow-compare-legacy-2026-10-04.json.gz
python -X utf8 scripts/validate_quaternary_workflow_compare.py run --manifest outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz --mode canonical --output outputs/quaternary-workflow-compare-canonical-2026-10-04.json.gz
python -X utf8 scripts/validate_quaternary_workflow_compare.py check --manifest outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz --report outputs/quaternary-workflow-compare-legacy-2026-10-04.json.gz --output outputs/quaternary-workflow-compare-legacy-check-2026-10-04.json
python -X utf8 scripts/validate_quaternary_workflow_compare.py check --manifest outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz --report outputs/quaternary-workflow-compare-canonical-2026-10-04.json.gz --output outputs/quaternary-workflow-compare-canonical-check-2026-10-04.json
python -X utf8 scripts/validate_quaternary_workflow_compare.py compare --manifest outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz --legacy-report outputs/quaternary-workflow-compare-legacy-2026-10-04.json.gz --canonical-report outputs/quaternary-workflow-compare-canonical-2026-10-04.json.gz --legacy-check outputs/quaternary-workflow-compare-legacy-check-2026-10-04.json --canonical-check outputs/quaternary-workflow-compare-canonical-check-2026-10-04.json --output outputs/quaternary-workflow-compare-comparison-2026-10-04.json
```

若内容不等价或保存核查失败，保留原失败，修复需另立版本；若整轮未变快或
方向不确定，如实保留，不能删减核查、换口径或把局部收益当作整轮通过。
