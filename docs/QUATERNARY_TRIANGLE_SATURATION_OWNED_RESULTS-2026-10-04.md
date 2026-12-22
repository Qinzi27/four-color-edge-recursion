# 外层轮次结果接管：完整等价与运行成本（2026-10-04）

本轮在975个冻结生产场景上观察到运行时间下降：两轮分别为12.85%和11.98%。
唯一计算改动是省去外层轮次保存新返回结果时的一次重复深复制；低色优先、
数学规则及完整返回轨迹保持不变。这是实现性能改进，没有增加四色推理覆盖。

当前状态：正式run、保存check及独立stdlib汇总复核全部通过。

## 1. 发布顺序、版本和唯一改动

先前四阶段成果已推送到提交
[`ab7d08f`](https://github.com/Qinzi27/four-color-edge-recursion/commit/ab7d08f5a66a15767307d40c42866f1d85133b45)，
该提交的数学验证和Pages发布均成功。随后才新增本轮owned版本；它及本报告
仍在本地，不包含在上述提交中。发布确认见
[回执](../outputs/publication-remote-confirmation-2026-10-03.json)。

实现入口为`propagate_owned_contacts`、`solve_owned_contacts`和
`solve_owned_triangle_saturation`。新实现标识为
`quaternary-triangle-saturation-owned-closure-v1`及
`quaternary-low-color-triangle-saturation-owned-v1`。
旧的MODEL、VERSION、POLICY与完整返回格式不变；实际运行的源码版本由本轮
manifest绑定，不用旧返回标签冒充旧实现。

旧外层轮次使用`"outcome": deepcopy(base)`，新版使用`"outcome": base`。
下层diamond调用产生独立新结果，随后本层只读base，下一轮的变化发生在work。
保留两份初始输入复制、每轮document快照、最终投影的深复制及全部下层行为。
最终深复制仍然必要，保证顶层结果与历史分离，并避免挂入rounds时形成自引用。

独立AST核对排除函数名、导入名、实现标识和说明文字的允许差异后，两实现
仅有这一处执行结构变化。输入、跨调用、三个外轮、嵌套条件EQ、证书与base、
最终投影的可变对象隔离均由合成测试覆盖。

## 2. 冻结范围与等价标准

[协议](QUATERNARY_TRIANGLE_SATURATION_OWNED_PROTOCOL-2026-10-03.md)沿用10月3日
批次名，实际冻结及正式计算于北京时间10月4日完成，时间字段采用UTC。
旧295份冻结来源逐字节保留，新增7份，共302份；直接输入为prefilter和profile
两轮的manifest、report及check，共6份。

| 对象 | 数量与边界 |
|---|---|
| 图记录 | 537；488准入，12导出失败、37几何审计失败继续排除 |
| 生产场景 | 975；所有阶段、域、关系、EQ、证书、事件、承诺及终态完整比较 |
| 条件诊断 | 1,846；保持原条件输入，全部结果与归档相同 |
| 声明条件回归 | 6,120；旧域模式转换为四进制states，并保留显式EQ |
| 检查点 | 537个图分片及48个规则批次，共585个gzip文件 |

每个生产场景、每个条件诊断做两轮反转顺序的AB/BA配对，每次返回都与已审计
旧归档比较，共11,284次计时调用。基线是当前prefilter实现。没有只比较最终
颜色，没有用原始oracle答案指导生产器。

计时阶段逐次完整比较；每项归档保留一份完整新输出及四次返回哈希，不重复
保存四份相同轨迹。保存复核核对这些记录，不重新执行已结束的调用。

6,120项规则回归各运行一次旧／新闭包，共12,240次不计入速度统计的调用。
两份完整结果均保存，5,544项为underdetermined，576项为conflict。这里的
conflict只指给定条件下的冲突；不能推出原图不可四色。声明引用可能重复，
不能按6,120个独立图、真实可达状态或任意赋值的穷举理解。

独立清单核查重新生成全部声明输入与四进制状态词，并核对2,236个继承／直接
检查点及条件分片的当前字节哈希。该前置核查不重读每份旧推理正文；原推理
证据的适用性由相同输入和完整输出等价继承。正式试验新oracle搜索为0。

## 3. 无profile配对计时

环境为CPython 3.12.14、Windows AMD64，单worker，decision_limit=128、
probe_limit=8192；无profile、work_log或额外预热。本任务所有测试及其他CPU
试验在正式测量前结束。仅对生产／传播调用计时，比较、哈希、规则回归、
读写与上一大输出释放在计时区间外。

| 范围 | 重复 | 旧版秒 | 新版秒 | 新／旧 | 运行时间减少 |
|---|---:|---:|---:|---:|---:|
| 975生产场景 | 1 | 76.643233 | 66.796305 | 0.871523 | 12.8477% |
| 975生产场景 | 2 | 74.445809 | 65.527254 | 0.880201 | 11.9799% |
| 1,846条件诊断 | 1 | 29.742655 | 22.221387 | 0.747122 | 25.2878% |
| 1,846条件诊断 | 2 | 30.444844 | 26.227117 | 0.861463 | 13.8537% |

逐项两次耗时中位数之比，再取全项中位数：生产0.836310，条件诊断0.799200。
这与总秒数比值权重不同，不能替代上表；不把两个重复合并以隐去波动。

本范围两轮均观察到提速，可以保留此实现作为后续对照。仅两轮、本机及相关
图／前缀样本不能建立普遍速度保证；也不能与上一轮不同时间测得的约62秒
直接比较。上一轮profile的56.47%复制自身占比不是本轮可节省的百分比。

## 4. 复制调用与整轮耗时

令C为外层闭包调用数、R为其总轮数。旧本层直接deepcopy调用为`3C+2R`，
新版为`3C+R`；每轮恰省一次。实际模块局部计数测试与保存轮次核对一致。

| 范围，按一个完整执行计数 | C | R | 旧直接复制 | 新直接复制 | 省去 |
|---|---:|---:|---:|---:|---:|
| 生产 | 5,042 | 5,042 | 25,210 | 20,168 | 5,042 |
| 条件诊断 | 1,846 | 1,848 | 9,234 | 7,386 | 1,848 |
| 声明条件回归 | 6,120 | 6,516 | 31,392 | 24,876 | 6,516 |

计数不含wrapper、下层diamond／wheel或deepcopy内部递归，也不代表复制字节、
内存峰值或整体运行比例；正式计时中未插入mock计数器。

正式run主循环777.066615秒，约12.95分钟，检查点共46,112,932字节。它包含
旧／新重复调用、规则回归、完整比较和证据读写，不是新版一次配色的用时；
不含入口归档绑定、prepare、项目测试和最终check。本次正式run无中断、无
失败，resumed_drawings=0、resumed_rule_batches=0。

11,284次计时调用合计392.048604秒，其余385.018011秒混合了未计时的规则执行、
比较、校验与I/O。现有记录不足以把这部分全部归于某一组件。因此若目标是
缩短整轮科研验证，下一步应先分别记录这些环节的成本，再选择优化点。

## 5. 测试、复核与证据

33项新增合成测试通过；完整unittest为1,866项、233.706秒，全部通过。
首次综合验证未完成，未生成报告，不能计为通过；中断原因未确定，
旧日志保留。复跑综合验证为1,866项、168.027秒，失败／错误／跳过均0，原有
有限数学样例检查通过。该中断发生在正式配对试验前，不混入正式计时。

- [完整验证报告](../outputs/validation-quaternary-triangle-saturation-owned-2026-10-04-r2.json)
- [前次验证未完成记录](../outputs/quaternary-triangle-saturation-owned-validation-interruption-2026-10-04.json)
- [独立实现结构核查](../outputs/quaternary-triangle-saturation-owned-implementation-review-2026-10-03.json)
- [独立冻结清单核查](../outputs/quaternary-triangle-saturation-owned-inventory-review-2026-10-03.json)
- [冻结清单](../outputs/quaternary-triangle-saturation-owned-manifest-2026-10-03.json.gz)
- [正式报告](../outputs/quaternary-triangle-saturation-owned-2026-10-03.json.gz)
- [保存结果check](../outputs/quaternary-triangle-saturation-owned-check-2026-10-03.json)
- [独立保存汇总核查](../outputs/quaternary-triangle-saturation-owned-summary-review-2026-10-04.json)
- [独立保存核查程序](../outputs/quaternary-triangle-saturation-owned-summary-review-2026-10-04.py)

manifest SHA-256为`74f4a763b394bc8671b97187e8e95086f4004978c50a34cecc8a056a2ab0d25e`；
report为`8d760e95a67d295bd61e7e1ae1a915ddf14c5d4087a3936c6dd0c7258df0fcd3`。
保存核查只读取已绑定证据并重算覆盖、完整等价、复制计数及时间算术；它不能
重新证明历史时钟值，也不重新运行生产器、传播器、检测器或旧精确搜索。

独立stdlib程序逐537图分片及48规则分片重算通过；同时独立重建全部6,120项
规则声明，将生产结果与原生产／prefilter／profile三份来源比较，将诊断与
条件分片及support源正文比较，并核对11,284个计时返回哈希及AB/BA顺序。
report与check的全部汇总一致，302来源和6份输入前后均未变化。
独立复核报告SHA-256为`3c0355e155ffe92bd639aa602cda6a6c88cf42b2ff8b8a8c4d699ec223868dca`。

## 6. 复现与下一步

复查现有报告时使用新输出名，避免覆盖冻结check：

```sh
python scripts/validate_quaternary_triangle_saturation_owned.py check --manifest outputs/quaternary-triangle-saturation-owned-manifest-2026-10-03.json.gz --report outputs/quaternary-triangle-saturation-owned-2026-10-03.json.gz --output outputs/owned-check-rerun.json
```

重新测量则先prepare一个新manifest，再run到新输出路径。每次重跑均保留自己的
源哈希、输入、检查点、计时及check，不拼接不同版本或不同试验的有利结果。

下一步优先对整轮验证分段计时，区分生产调用、规则回归、档案读取、完整比较
和写盘；保持同一owned生产器，避免一边改算法一边改变测量口径。若继续减少
下层重复复制，另立版本，并保留相同的快照隔离与完整等价测试。

数学方面，本轮没有新增完成案例、减少试探或改变承诺顺序。975场景／4,067次
实际提交的已有安全证据沿完整等价继承；持久矩阵中的1,846项联合障碍仍未被
学习删除，原有条件反证仍全部有效。一般可延拓性、结构覆盖与完备性仍未证明。
