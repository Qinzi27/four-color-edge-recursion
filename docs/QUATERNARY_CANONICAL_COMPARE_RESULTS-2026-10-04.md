# 完整JSON比较复用：局部成本验证结果

日期：2026-10-04。冻结版本：`quaternary-canonical-compare-experiment-v1`。

本轮通过复用一组比较中的期望结果编码，降低了完整结果比较与hash的局部成本。
在相同保存结果上，生产组两轮耗时分别减少60.77%和60.89%，条件组分别减少
59.52%和60.43%；完整内容和旧格式SHA-256均保持一致。这个结果支持下一步
接入完整验证流程，但还不能作为整轮验证或配色算法提速60%的证据。

本轮没有运行配色、传播、结构检测器或精确求解器（oracle），没有增加数学
推理规则或新的可延拓性结论。低色优先及已有算法保持不变，成果目前在本地。

## 改动与比较语义

新增[比较器](../scripts/quaternary_canonical_compare.py)、
[实验入口](../scripts/validate_quaternary_canonical_compare.py)、各自18项测试及
[预声明协议](QUATERNARY_CANONICAL_COMPARE_PROTOCOL-2026-10-04.md)。旧307项
来源逐字节保留，本轮冻结来源共312项。

`FrozenJSONExpectation`在当前四比较组开始时，将expected编码一次并计算hash；
每次actual各编码一次，先比较完整字节，再从本次actual字节计算hash。
hash相同不能替代完整内容相同，也没有跨组或按对象身份复用的缓存。

每组旧流程执行13次完整对象序列化，新流程为5次；旧流程另外执行的小hash
字符串检查不计入这两个数字。新版本同时统一了完整比较与hash的紧凑UTF-8
表示，因此实测收益包含这两方面，不能全部归因于少做8次序列化。

支持范围是Python标准JSON编码器在排序键时接受、数字有限且可严格UTF-8
编码的数据。保持tuple/list的JSON等价和原字典键转换语义，区分bool/int、
`1/1.0`及正负零，不做Unicode正规化或数字强制转换。非法数据（包括NaN/Inf、
代理码点、循环、不可排序混合键等）明确拒绝；非法expected可能比旧流程
更早报错，这不属于合法结果的成功比较。

失配继续使用旧`EquivalenceMismatch`，从实际比较的字节重建完整expected及
actual，保存差异见证。这里的变异隔离仅指这两个结果；`context`沿用旧引用
语义，没有新增深复制或不可变保证。期望快照不跟随原Python对象的后续修改。

## 输入与证据覆盖

- 沿用537个图记录，488准入，保留49项旧排除（12导出错误、37几何审计错误）。
- 比较975个生产场景、1846个条件诊断；6120项声明规则结果另作不计时回归。
- 直接冻结7个归档输入；两套上游归档各537个图分片和48个规则分片，共1170件。
- expected来自较早的owned完整结果，actual来自后续workflow-cost完整结果，分别
  读取解析；按图身份、场景、条件index和输入hash对齐，不只核对终末颜色。
- 共11284个计时组、45136次计时actual比较；两版本各22568次。完整对象序列化
  按调用结构分别为73346次和28210次。规则另有12240次不计时actual比较。

每个输入的上游归档只保存了一份完整actual，本轮将其重复比较四次，模拟
原paired组的核验工作量。没有重新获得或重演四份历史完整算法返回。
6120项规则不是6120个独立图，也不是一次新的规则soundness穷举。

本轮新存537个图和48个规则元数据分片，共585件、1,389,483字节。完整结果
仍在原归档，由manifest和原始文件hash绑定；新元数据不能单独替代这些完整
结果。正式运行连续完成，恢复次数0，无正式失败分片。

## 局部配对测量

CPython 3.12.14、Windows AMD64、单worker。每个输入做两轮AB/BA反转；
计时包含expected编码/hash、四次actual编码/完整比较/hash及组内对象释放。
读取、解压、解析、组返回后的核查和写盘在组计时之外。没有额外预热或profile，
正式计时期间未并行本任务其他CPU实验。操作系统与CPU缓存状态未受控。

**计时元数据更正：** 冻结manifest和report的环境字典继承了旧标签
`time.perf_counter`，实际源码四处计时调用均为`perf_counter_ns`，所有`*_ns`
值均为整数纳秒。已保存[单独更正说明](../outputs/quaternary-canonical-compare-timer-metadata-note-2026-10-04.json)，
绑定manifest、report及源码hash。原冻结文件、测量值和比例均未改动；下一版本
修正标签。静态调用核查与保存算术复核不等于重新测量历史时钟。

| 结果组 | 重复 | 旧完整比较/hash（秒） | 复用编码（秒） | 耗时减少 |
| --- | --- | ---: | ---: | ---: |
| 生产，975项 | 1 | 75.259875 | 29.526811 | 60.77% |
| 生产，975项 | 2 | 74.009814 | 28.943562 | 60.89% |
| 条件，1846项 | 1 | 41.723100 | 16.889653 | 59.52% |
| 条件，1846项 | 2 | 40.897847 | 16.184528 | 60.43% |

按生产与条件累计秒数合并，重复1减少60.32%，重复2减少60.73%；两轮累计
为231.890635秒→91.544554秒，减少60.52%。逐项两重复中位时间比的中位数
分别为生产0.401885、条件0.398656；其权重不同于累计秒数比。

本轮局部实验主循环为477.141135秒，包括两套比较、输入读写、额外核查和规则
回归等；不包含入口绑定及最终报告写盘。它不是一次配色耗时，也不是上一轮
完整算法工作流的同口径总墙钟，不能拿来与上一轮1164.296082秒直接计算提速。
同样，不能把60.52%直接乘上上一轮某阶段时间并宣称已实测整轮收益。

## 验证与复现

36项新增专项测试通过，包含有限JSON值交叉比较、非法输入拒绝、变异隔离、
模拟hash碰撞、序列化操作数，以及清单错序/缺漏/损坏拒绝和失败证据保留。
完整测试与综合验证各运行一次，均1929项通过，0失败、错误或跳过：

```powershell
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-quaternary-canonical-compare-2026-10-04.json
```

两次单测用时分别201.843秒和199.792秒；综合验证的旧有限数学样例也通过，
见[验证结果](../outputs/validation-quaternary-canonical-compare-2026-10-04.json)。
上述验证输出已存在，复跑请选择新文件名，完整prepare/run/check命令见协议。

[标准保存核查](../outputs/quaternary-canonical-compare-check-2026-10-04.json)
通过：重新读取完整上游结果，使用旧严格JSON比较与旧digest验证覆盖、相等、
hash及计时算术。保存核查未执行新比较器、计时组、算法或oracle。

[独立stdlib复核](../outputs/quaternary-canonical-compare-independent-review-2026-10-04.json)
也通过。[可重放脚本](../outputs/quaternary-canonical-compare-independent-review-2026-10-04.py)
不导入项目模块，另行读取并重建完整输入/结果、AB/BA、hash和汇总，核查312项
来源、7项直接输入、owned的6项直接先祖输入以及父归档显式引用的3409件文件。
1170件完整上游分片和585件新元数据、45136次计时返回hash、12240次规则返回
hash及22568次历史保存返回hash均通过。另用AST确认实际计时调用并披露旧标签。
各组总计323.435189秒不超过477.141135秒主循环；没有重测历史时钟。

独立脚本6项合成测试通过；它及本轮receipt是后补审查工具，位于312项冻结
来源之外。其输入身份、完整内容与汇总复核没有运行新比较器、算法或oracle，
也没有重新审查旧精确求解证据库。

主要冻结证据：

| 文件 | SHA-256 |
| --- | --- |
| [manifest](../outputs/quaternary-canonical-compare-manifest-2026-10-04.json.gz) | `eeb634593bc93583cf07e0739c3d3ab18353243a0c1452d72ee2353d88854c9a` |
| [report](../outputs/quaternary-canonical-compare-2026-10-04.json.gz) | `e7194733c2a17f0561605a1bc348c800a307c55462589620695df28824c2bf99` |
| [标准check](../outputs/quaternary-canonical-compare-check-2026-10-04.json) | `dfbc1d18b7117b4f21f12991da716058b268081d49ebb5e7d8e71941b9794e38` |
| [独立脚本](../outputs/quaternary-canonical-compare-independent-review-2026-10-04.py) | `49e7c249baeeea1e7c85beb8a156da8371a48db7799ae60202702e3e3712e9bc` |
| [独立receipt](../outputs/quaternary-canonical-compare-independent-review-2026-10-04.json) | `bf9b82f57bf2b32ea1250aac376d8cb6d4a2beabb5dceca293f7903da5ca2d07` |
| [计时标签说明](../outputs/quaternary-canonical-compare-timer-metadata-note-2026-10-04.json) | `a80e219697c6c893bb8a19eafa7bf55a311a710574927a559cecefe1df4981ae` |

## 下一步与数学边界

局部收益的两轮方向一致，完整内容及旧hash保持，已达到协议中进入下一阶段的
门槛。下一步另立完整工作流接入版本，在真实产生结果的每组内复用expected
快照；修正环境计时标签，保留同输入、完整输出和独立保存复核，再测整轮成本。
先保持其他复制策略、压缩、并发和核查范围不变，以便确定接入本身的影响。

本轮没有增加安全落名样本：此前975场景／4067实际提交的证据仍来自旧算法
验证及完整等价链；1846项持久联合障碍仍未被学习器删除。一般可延拓性、
结构覆盖和完备性仍未解决，不能将这次工程优化称为四色定理的新证明。
当前无需维护者补图或人工操作。
