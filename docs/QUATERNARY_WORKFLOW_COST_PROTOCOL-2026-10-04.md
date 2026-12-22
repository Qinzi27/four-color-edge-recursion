# 完整验证流程分段成本定位：预声明协议

日期：2026-10-04。版本：`quaternary-workflow-cost-v1`。

## 问题与冻结边界

上一轮 owned 外层证据复制优化完成；其正式主循环记录为777.066615秒，
配对调用合计392.048604秒，余下385.018011秒尚不能直接归因于I/O。
本轮重新测量同一工作量，定位剩余成本。**不修改数学规则、低色优先、
owned生产器或旧核查器，不引入新推理、缓存、oracle救援或学习删减。**

旧302来源逐字节保留，新增计时器、入口、各自测试及本协议，共307来源。
直接输入为上一轮owned的manifest/report/check三个完整文件；其中继承的
六直接输入和更早归档通过原`owned.bound_manifest`绑定。
manifest另冻结全部records/rules的规范JSON哈希、环境、资源、范围及来源。
准备只生成声明，不执行正式语料；小型合成开发测试与正式语料分开。

## 输入与执行

- 原537记录、488准入、49排除（12导出、37几何审计）；975生产场景、
  1846条件诊断、6120声明规则案例。保留所有原几何条件、历史和输入顺序。
- 每生产/条件输入，prefilter与owned各两次；AB/BA顺序仍由
  drawing index + scene index（条件再加diagnostic index）决定。
  共3900生产调用、7384条件调用，即11284次配对调用。
- 每规则输入先prefilter后owned各一次，共12240次规则调用。
  本轮只为过去未计时的规则调用增加外部计时；规则集合并非实际可达状态普查。
- 单worker；decision limit128、probe limit8192；不warmup、不profile、不启用
  work_log、不并行运行其他项目测试或实验。保持原CPython环境。
  无新增应用层缓存；不清空操作系统文件缓存，因此不是受控冷缓存实验。
- 0新oracle查询。每次配对调用后的全部输出与冻结原归档一致；规则保存
  old/new两份完整结果并全字段比较。安全证据通过同输入、同完整输出继承。

## 互不重叠的计时阶段

使用`perf_counter_ns`记录相对起点的整数纳秒区间；只允许单层measure，
任何重入测量拒绝。`wall_ns = sum(各阶段区间) + unassigned_ns`。
剩余调度包含计时记录开销、释放旧对象、未单独包装的计数、进度输出等；
不能把它全部解释为计时器开销。Python捕获的运行异常会保留partial账本，不能当作完成；
进程被外部终止或机器断电时，只保证已完成原子发布的文件，不保证最终异常账本存在。

| 阶段 | 实际范围 |
|---|---|
| entry_binding | 新清单、旧完整输入声明及归档链绑定、环境和hash |
| archive_context | 原owned.context，包括文件hash、解压/解析和完整来源比较；不是纯I/O |
| production_old / production_owned | 两版本完整生产调用及极小外部计时包装 |
| diagnostic_old / diagnostic_owned | 两版本完整条件闭包调用及极小外部计时包装 |
| paired_expected_hash | 配对开始前的期望完整结果hash |
| paired_compare_hash | 每次返回后的完整输出比较、hash及hash相等检查 |
| rule_old / rule_owned | 原来未计时的规则闭包调用 |
| rule_compare_hash | 规则完整比较、结果hash、记录组装及复制计数 |
| online_drawing_verify | 原owned.verify_drawing，包含再次读取归档及完整support来源体检查 |
| online_rule_verify | 原owned.verify_rules，无算法重跑 |
| checkpoint_write | 完整585分片的原子写入，包括序列化、gzip与文件系统操作 |
| checkpoint_reference_hash | 已写分片的文件字节hash |
| final_binding / post_check_binding | 主循环末尾、保存复核后的来源和输入漂移检查 |
| summary | 原owned.summary重建 |
| paired_report_write | 兼容原owned格式的完整汇总报告写入 |
| saved_check | 原owned.check全量保存复核，含自己的入口绑定、读取、比较、汇总及receipt写盘 |
| artifact_reference_hash | 配对报告及保存复核receipt的字节hash |

阶段表是不同操作的**独占墙钟成本**。例如saved_check包含自己的读取，不能再
额外加一份其内部读取时间；本轮不进一步分解opaque旧函数。
每次配对调用仍按旧接口另记内部`perf_counter`秒数；它嵌套在相应阶段内，
只作跨输出绑定和包含关系检查，**不得与外层阶段相加**。

另记录主循环起止，位置沿用旧实验：入口完成后，至最终配对报告写盘前。
本轮该区间还含必要的新计时调度，不能精确还原旧777秒的历史构成。
总墙钟从entry_binding之前开始，到saved_check、文件hash及末次漂移检查之后
封存账本；不含Python启动/import、prepare、项目测试、封存时点后的账本复制/汇总、
成本receipt自身最后的组装/验证/写盘及之后的独立check。
故不能把本轮总墙钟直接同旧主循环比提速。

## 保存与复核

正式测量使用全新输出路径。若已有总报告、配对报告、检查receipt或检查点目录，
直接拒绝；本轮不续跑并混合旧时钟。中断/异常时保留全部原始分片、失败证据和
partial账本，下次需新名称完整重测。旧owned入口的续跑能力保持原样。

保存的配对报告和585分片保持原owned字段、母manifest哈希及完整结果，交由
未改动的`owned.check`逐条核查。外层成本报告绑定其报告/receipt字节hash及新
清单。独立check再次运行原保存核查器（0算法重跑），并重算阶段总计、次数、
无重叠/无负数/无越界、失败阶段数、剩余时间、调用次数及内外计时包含关系。
完整阶段顺序另由输入清单独立生成并冻结哈希；主循环起止必须落在入口结束与
首个主阶段之间、汇总结束与报告写盘开始之间，不能把入口或最终核查并入。
记录时钟只能检查算术和绑定，不能追溯重新测出历史时间。

测试在正式测量前完成：计时器假时钟/异常/重入/非法值/副本隔离；合成图上的
原返回完整等价、AB/BA和调用次数；损坏/漏项/旧路径拒绝、失败保留；保存核查
禁用全部算法。同时运行项目规定的完整unittest与validate.py。

## 报告与下一步决策

报告原始纳秒、秒数和明示分母的占比，同时保留完整核查与未知边界。
按实测排名选择下一轮单项改动，不能先删除核查或减少输入后宣称同工作量提速。
本轮不检验一般可延拓性、覆盖或完备性，也不构成新的四色定理证明。

## 复现入口

在项目根目录运行；Python3.10+，标准库。再次运行时为全部输出选择新的批次名。
协议固定的父归档路径保持不变，不向被测方法供应oracle颜色。

```powershell
python -X utf8 scripts/validate_quaternary_workflow_cost.py prepare --manifest outputs/quaternary-workflow-cost-manifest-2026-10-04.json.gz
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-quaternary-workflow-cost-2026-10-04.json
python -X utf8 scripts/validate_quaternary_workflow_cost.py run --manifest outputs/quaternary-workflow-cost-manifest-2026-10-04.json.gz --output outputs/quaternary-workflow-cost-2026-10-04.json.gz
python -X utf8 scripts/validate_quaternary_workflow_cost.py check --manifest outputs/quaternary-workflow-cost-manifest-2026-10-04.json.gz --report outputs/quaternary-workflow-cost-2026-10-04.json.gz --output outputs/quaternary-workflow-cost-check-2026-10-04.json
```

`validate.py`本身允许覆盖指定路径，执行前确认新文件名尚不存在；本轮入口和
其派生证据路径均自带拒绝覆盖。历史日志保留，含本机环境的终端日志不作为公开报告。
