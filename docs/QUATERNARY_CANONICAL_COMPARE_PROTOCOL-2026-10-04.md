# 完整JSON比较复用：局部基准预声明

日期2026-10-04；版本`quaternary-canonical-compare-experiment-v1`。

## 目的与范围

上一轮分段测量中，配对期望hash及逐次完整比较/hash为120.680850秒，占其
主循环13.73%。本轮新增单组期望快照比较器，验证语义及局部运行成本。
不修改owned配色、低色优先、数学规则、原保存核查器或旧307来源。
新增比较器、基准入口、各自测试及本协议，共312冻结来源。

本轮**只读并比较完整保存结果，不运行配色、传播、检测器或oracle**。
旧owned完整归档为expected，后续workflow-cost完整归档为actual，分开解析。
双方此前的完整等价核查由绑定的旧receipt支持，本轮重新做完整内容比较。
每项仅保存过一份完整actual，将它重复比较四次是在模拟一组paired的核验量，
不能说重新获得或重演了历史四份完整算法返回。新计时不含算法执行。

## 编码与可靠性边界

`FrozenJSONExpectation`仅在当前比较组内保存不可变规范字节和hash。
采用旧digest的`sort_keys=True, separators=(',', ':'), ensure_ascii=False`
和严格UTF-8编码，另明确`allow_nan=False`。成功必须比较**完整字节**，
然后从本次actual字节计算SHA-256；不以hash相同代替内容相同。

支持域为标准JSON编码器在`sort_keys=True`下可编码、数字有限且字符串可用
严格UTF-8表示的数据。沿用其tuple/list、支持的字典键和排序语义，不做Unicode
正规化或数字强制转换。NaN/Inf、孤立或显式代理码点、不可排序混合键、循环、
未支持类型均拒绝；非法expected可能较旧代码更早拒绝，不能记为通过。
不为验证类型而先额外遍历整个数据树。

失败沿用旧`EquivalenceMismatch`，从已比较字节重建完整expected和actual，
保留context，防止调用者后续变异破坏差异见证。这里保留JSON线格式语义，
不承诺Python容器类型/对象身份相同。冻结快照后不再跟随原expected变异。

旧每组四比较包括：expected hash一次；每actual完整old same两次序列化、
actual digest一次，共13次完整对象序列化；另有小hash字符串检查。
新为expected一次、actual各一次，共5次。计数测试必须区分大对象与hash字符串。
新版本同时统一了内容比较与hash的紧凑UTF-8表示；观察到的性能差不能都归于
单一减少序列化次数因素，更不能把13→5直接解释为61.5%耗时改善。

## 输入冻结与覆盖

直接绑定7个文件：workflow-cost manifest/report/check/independent-review四件，
owned manifest/report/check三件。cost report内的paired与saved-check、cost
check内的evidence-check继续检查引用hash；两族各537图+48规则，共1170上游
完整分片hash逐件核对。入口通过原cost.bound_manifest绑定继承声明和来源。

新manifest保存312来源、7输入、全部上游分片hash、原母manifest hash、
537有序图身份/场景/条件计数及expected/actual引用，以及48批规则身份引用。
保留488准入与49原排除（12导出、37几何审计），不把排除算作成功场景。
生产975项，条件1846项，共2821项；按drawing key、scenario、条件index及
input_sha256对齐，拒绝缺漏、重复或错序。沿用原清单，无新增抽样种子。
6120规则仅作不计时比较回归，双方完整规则分片先核对一致，输入前提保持。

## 测量方案

- 单worker，标准库`perf_counter_ns`整数纳秒；2次重复，legacy/canonical按
  drawing index + scene index + repeat决定AB/BA，条件再加conditional index。
- 每次计量**整个四比较组**：包括expected首次编码/hash、四次actual编码/
  完整比较/hash和组内对象释放；不能把新期望快照构造移到计时外。
- 文件hash、读取、gzip解压、JSON解析、组返回值核查、保存复核、写盘在
  组计时外。新旧方法都使用相同已解析对象；没有额外warmup、profile或work_log。
  不清空操作系统/CPU缓存，重复读取和比较的缓存状态不当作受控冷启动。
- 2821项×2重复×2版本=11284计时组；每组4actual，共45136次actual比较，
  每版本22568次。旧大对象序列化73346次，新28210次，是按冻结调用结构的
  操作数，不是实时CPU指令数、递归次数或独立数学样本。
- 6120规则每版本1次比较，共12240次**不计入局部速度统计**的actual比较。
  这些比较运行旧/新比较器，不运行规则推理器，也不声称新规则soundness检查。
- 正式计时期间不并行本任务的其他CPU实验或完整复核。预声明调用量、资源
  和有限输入保持；若异常/中断，没有完成报告即为未完成。

每重复分别报告按生产/条件分组的累计legacy/canonical纳秒及比值，另列逐项
两重复中位时间比的中位数。后者权重不同，不能替换总时长比；无成功概率声明。
计量的是已保存对象的比较器局部成本，分布、对象寿命与真实生产执行可能不同。
不将局部节省直接乘上上一轮120.680850秒，不能据此宣称整轮已实测提速。

## 保存、恢复与独立核查

新增537+48元数据分片，保存逐项身份、输出hash、四次返回hash、两轮顺序和
整数纳秒；完整expected/actual保留在原归档并由manifest及其raw-byte hash引用。
不把只有hash的元数据冒充完整结果副本。失败保留完整差异证据和已完成分片。
正式入口拒绝已有报告或检查点目录，不混合恢复前后的计时；若重测需新文件名。
入口绑定错误直接失败；进入正式主循环后被Python捕获的异常另存failure。
外部终止时不保证有异常receipt，只保证已经原子发布的文件。

标准check重新读完整上游结果，使用旧严格JSON比较与旧digest核对相等、覆盖、
hash和计时算术，不重跑计时组或新比较器，不重新测历史时钟。
独立stdlib脚本不import项目模块，另重建输入、全结果相等、AB/BA、hash和汇总。
源码与输入在边界重新hash；后补的独立审查脚本与receipt不属于312生产来源。

先跑合成测试，覆盖数字/Unicode/键序/tuple-list语义、非法数据、变异隔离、
模拟hash碰撞、操作数、完整失配证据、漏项/错序/损坏拒绝、无算法保存复核、
拒绝覆盖及失败保留；冻结后跑全unittest及项目validate，再执行正式局部基准。

## 复现与下一步决策

从项目根目录运行，Python3.10+，再次运行选全新输出名：

```powershell
python -X utf8 scripts/validate_quaternary_canonical_compare.py prepare --manifest outputs/quaternary-canonical-compare-manifest-2026-10-04.json.gz
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-quaternary-canonical-compare-2026-10-04.json
python -X utf8 scripts/validate_quaternary_canonical_compare.py run --manifest outputs/quaternary-canonical-compare-manifest-2026-10-04.json.gz --output outputs/quaternary-canonical-compare-2026-10-04.json.gz
python -X utf8 scripts/validate_quaternary_canonical_compare.py check --manifest outputs/quaternary-canonical-compare-manifest-2026-10-04.json.gz --report outputs/quaternary-canonical-compare-2026-10-04.json.gz --output outputs/quaternary-canonical-compare-check-2026-10-04.json
```

`validate.py`自身允许覆盖指定文件，执行前确认新路径不存在。若完整等价或
保存核查失败，保留失败并修复另立版本；若一致且局部收益稳定，再决定是否
另立完整工作流接入版本做同清单整轮验证。此次只完成该局部门槛，不自动混入
其他算法复制优化、并行化、减少测试或压缩变化；数学可延拓性和完备性不变。
