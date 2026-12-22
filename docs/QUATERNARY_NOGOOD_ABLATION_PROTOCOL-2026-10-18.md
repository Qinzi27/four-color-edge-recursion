# 初态组合试探的同输入成对消融：预声明协议

日期：2026-10-18。研究发起思路属于 Qinzi27。

## 问题和版本

固定 raw-start 结构流程，只切换初态 `probe_history_pair`：开启 on 与关闭 off。
检验组合前扫是否改变候选、完整关系矩阵、实际提交／拒绝或最终配色，并记录
其本次完整结构流程成本。旧 350 项来源逐字节保留。新 core、checker、runner
及三个测试文件和本协议，共增加 7 项，正式冻结 357 项。冻结后不改源码；
需要修复时另立版本与新清单，不覆盖旧结果。

两模式用相同原始共边与锚点、相同几何／side 顺序；初始化 `decision_limit=0`
且 `probe_limit=0`。相同 cap32 候选对清单均保存，on 执行清单全部试探，off
执行零次试探；off 仍调用空禁配闭包。其余闭包、最低色决定、完整关系传递、
拒绝后的重建及连续链全部相同。每条运行从原始输入重新开始；不继承另一模式
或旧运行的中间状态、决定、未来颜色。未反证仍为 inconclusive。

## 输入和开发关系

1. 2026-10-09 fresh 清单中全部 84 图，顺序不变。这是原 2×2 格各三种对角线
   选择的 81 终态及固定构造顺序全部前缀，精确 stroke 键去重后 84 图。所有
   输入均为已经使用过的开发／回归数据，非独立新图族、非保留测试集。
2. 2026-10-01 triangle-saturation 清单 `records[10]` 的同一张 11 面开发图，
   key `b3efb8c9c80d16bd47582206a118895255e72660650ced00424d701e63ba0b91`。
   保留两个原有场景：one-bounded-anchor（S1=1）、legacy-frame-anchors
   （S0=1,S1=2）。选择它是因为既往有学习，明确属于正例开发控制；不能作
   未知输入成功概率。原图含外面 11 面、19 对真实共边、192 条源 stroke。
   复用已经冻结的 `order-probe-geometry-strokes256-v1` 导出几何，重新由
   原画与锚点建立 adapter 并审计；不重跑默认 80-stroke 几何导出器。

总数 86 对、172 条运行；无随机种子，无新的同构去重、无结果筛选。原始清单
仅提供几何和输入；生产器不读取旧 result/envelope 或 oracle 答案。
同一几何不同锚点、相关历史前缀及 on/off 配对不能算作独立样本。

## 资源、顺序和持久化

- 每条链上限 44 个事件，另计首步，故每条最多 45 新事件；全轮最多 7740。
- on 每输入最多 32 次初态 pair probe，全轮最多 2752；off 严格为零。
- 单条结构与离线审计各软限 1200 秒；整轮软限 7200 秒。
- 原始精确求解每查询 node_limit=200000。限时在调用边界检查，非硬中断。
- 按清单 pair 序号交替 on→off、off→on，单进程顺序执行；本轮不同时运行
  其它由本任务发起的计算密集型测试，以减少配对计时干扰。
- 清单固定 source/input SHA256、顺序、环境、资源和选择规则后才运行。
  每条结构结果或显式错误写入独立 gzip 分片；完整 172 项有序索引落盘并
  读回后，才进入任何原始共边 exact 查询。生产器在线反馈次数为零。
- 文件排他新建。异常或中断保存 incomplete 与已落盘引用；超时、unknown、
  错误和事件预算耗尽不记作无解或通过。正式失败不得删除后只呈现重跑成功。

## 三层核查

规则实现：新 checker 显式绑定 mode，on 校验完整候选覆盖与全部 probe 证书，
off 校验零 probe、零 learned；核对初始化零预算和完整 first-step/chain。
复用既有证书重放器，不调用 producer 或 exact 搜索。专项用小抽象图、篡改
夹具检验隔离、保解、模式覆盖等；单元夹具不计入正式 86 对。

逐步可延拓性：离线 oracle 仅接收原始真实 separator 邻接、原始锚点、实际
累积承诺及明确的审计文字。复用已冻结 fresh 的义务提取器，分别检查 raw→base
初始化删减、初态闭包、首步、完整 chain 的所有前缀与一元／二元删除。新 runner
复制旧 offline 审计流程并改为调用 mode-aware checker，不通过改 schema 或
monkeypatch 冒充旧运行。原始前提 SAT 见证须被完整域和矩阵保留；定位第一处
before SAT→after UNSAT。两模式独立保留各自查询及证书，不将重复义务当独立收益。

完整流程：区分 prefix_audit_passed、completed、预算耗尽、producer_error 与
unknown；首次决定是本轮新事件，不能因它成为 chain seed 而漏计。保存证据复查
从所有分片、原始查询及 exact 证书重建比较和汇总，producer/exact 搜索重跑均为零。
几何解析和调度沿用已有代码并经几何审计，不声称所有基础设施完全独立。

## 成对比较与成本边界

初始化 base 与候选清单必须全文一致。比较完整决定轨迹（kind、literal、selection、
commitments_before/after）及完整语义状态（document、n×n relations、domains、
status、实际 commitments、trial 的临时 assumption），覆盖 base、初始 closure、
每个 trial/after 和终态。剔除的只是 proof 容器差异，不能只比较候选域或最终颜色。
保留首差位置和状态哈希；所有原始状态均留在结构分片，可进一步定位差位。

只有初态闭包具有预先保证相同的前提，单列 on 相对 off 的额外一元／无向二元
删除。路径分叉后的对应序号差异只叫状态差，不累计为相同前提下独立推理收益。
分别汇总 84 回归图与 2 控制场景，不将控制的学习被大批零学习输入稀释。

producer_seconds 是一次完整结构调用，含其内置证书核验，不含分片写盘或离线
oracle；barrier 时间另含序列化与来源核对。按输入配对报告 on/off 秒数、汇总差
与比值。这是一次交替顺序运行，无重复计时，不能断言稳定速度、统计显著性或
跨机器泛化。开关只针对初态组合前扫，不是移除全部二元闭包／禁配机制。

有限通过不证明一般覆盖、必然延拓、成功终止、算法完备性、四色定理或原创性。

## 复现

使用 Python 3.10+（核心标准库）；命令中的日期后缀可换成新的唯一 run ID。

```text
python -X utf8 scripts/validate_quaternary_nogood_ablation.py prepare --manifest outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz
python -X utf8 scripts/validate_quaternary_nogood_ablation.py run --manifest outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz --output outputs/quaternary-nogood-ablation-2026-10-18.json.gz
python -X utf8 scripts/validate_quaternary_nogood_ablation.py check --manifest outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz --report outputs/quaternary-nogood-ablation-2026-10-18.json.gz --output outputs/quaternary-nogood-ablation-check-2026-10-18.json
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-nogood-ablation-2026-10-18.json
```
