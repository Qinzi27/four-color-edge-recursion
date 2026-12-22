# 禁配关系进入一次真实低色决定：预声明协议

日期：2026-10-09。研究发起思路属于 Qinzi27。

本轮承接 10 月 8 日的真实历史禁配结果，将完整关系矩阵用于一次新的低色
试探与提交／拒绝。只实现一个候选的事件，不循环寻找成功颜色，不替换旧完整
生产器。该范围用于检验约束继承、每步可延拓性和实际增量，不主张一般完备性。

## 版本与输入冻结

旧 327 项来源逐字节保留。新增：

- `scripts/quaternary_nogood_step.py` 与对应单元测试；
- `scripts/check_quaternary_nogood_step.py` 与对应单元测试；
- `scripts/validate_quaternary_nogood_step.py` 与对应单元测试；
- 本协议。

合计 334 项正式来源，prepare 在正式新生产计算前保存其 SHA256。开发单元
夹具明确与正式运行分开。结果文档及 NEXT_STEP.md 不属于冻结数学来源。

绑定 2026-10-08 的 history-nogoods manifest、report、producer index、saved check，
以及全部 36 个结构分片的原始字节。按原清单顺序消费每个分片内完整 closure
证据，不根据旧 oracle、学习条数或是否成功筛选。使用全部 36 个前缀：24 个
未定态和 12 个终态。它们来自 6 个相关归档几何变体、12 个场景，每图 11 个
由几何面映射得到的侧变量；这是开发延续检验，不能称为未见图族盲测。

本轮不重新生成上一轮 690 个条件试探。只消费 closure 的基础历史、9 条已获证
禁配及完整矩阵，并核验实际使用的全部证明。未进入 closure 前提的 681 次
inconclusive 试探不是新决定的输入。完整原分片仍绑定，不能裁去有用证据。

来源适配独立从原归档精确重建同一个事件前缀，再与保存 scope 全文核对；
数学 checker 完整核验实际使用的前缀、几何、结构证书和闭包。未使用的未来
事件只由完整归档字节绑定，不参与选面、选色或当前前提，也不再反复作数学
重放。允许在一次运行内复用只读解析，所有来源在开始和结束核对字节摘要。

没有随机选择（random_seed=null），不作同构或颜色对称商去重。本轮不新增
二元探测目标，不读旧 1,846 项 oracle 负例目录指挥算法。

## 一次决定的数学语义

令 G 表示原始真实共边，S 表示初始锚点及已发生的真实 commit。父证据证明
当前矩阵 M 保留 E_G(S) 中的所有解。父 records 保留禁配完整证书，不能只
保存单面候选 domains 而遗失二元限制。

1. 当前父矩阵若已 solved 或 conflict，返回 terminal；不试探、不新增承诺。
2. 否则使用当前闭包域与冻结几何调度选择一个未定侧，取其最小候选 c。
   只读当前状态，不读归档中的下一次选择。
3. 从父完整矩阵逐项保留与 v=c 相容的颜色对。另从父持久 document 重建
   当前对角候选 states，并增加这一个临时 anchor，运行旧结构传播器。
4. 将该结构矩阵与父矩阵的条件投影逐项取交，执行关系闭包，保存两个来源、
   投影、交集、闭包轨迹和输出。两项来源在 G∧S∧(v=c) 下均保留合法解，
   取交与获证闭包因此不会误删该条件下的完整解。
5. 若条件结果冲突，记为 reject，解除临时 anchor。从父 document 和父矩阵
   重建“排除 v=c”的持久状态并传播，不能继承失败试探的其它状态、EQ 或承诺。
   S 不变；本轮到此停止，不继续尝试下一个候选。
6. 若条件结果未冲突，实际 commit v=c，令 S′=S∪{v=c}，after 保留完整条件
   矩阵和结构证据。非冲突仍是 inconclusive；只有完整合法配色才能声称给出
   完整见证。选择安全性由后续离线 oracle 核查，绝不反向救援生产器。

继承限定为同一原图全文、无临时假设、实际承诺单调增加：

    G AND S′ => G AND S => previously certified nogood。

新状态承诺与完整事件证明同时核验，摘要不能代替全文。换图、改名、撤销
承诺或切换假设不在此继承范围。新格式与旧 triangle run 明确分开，不能
伪装为旧生产策略的历史。该 API 目前只从旧获证父状态执行一次事件，尚不是
任意长度的新历史求解循环。

## 独立核查与有限测试

独立 step checker 不调用新生产器、生产投影／交集 helper 或 exact solver。
用文字颜色对集合重建条件投影与交集，重建 trial/reject document 与实际承诺，
复用旧独立结构证书 checker 及闭包集合审计。几何与选面约定沿用冻结 helper，
共享边界在结果中说明。颜色／索引／掩码坚持字面整数，拒绝 bool/float 混用；
几何仅允许有限浮点值，scope 全文比较保留 JSON 类型。

专项应覆盖：低色选择、终态零调用、拒绝试探解除、同图单调继承、整矩阵
保留、哈希／角色／状态篡改、输入对象变异、假冲突、遗漏或增加删除，以及
将所有生产器／oracle 别名禁用后仍能重放保存证据。以小规模原始赋值枚举
核查规则保解；较大抽象负控不伪称具有平面几何实现，也不冒称完整穷举。

## 正式执行和 oracle 隔离

先通过全部 unittest 与项目 validate，再生成全部 36 个新单步结果。全部
结构分片及完整 producer index 保存后，才开始新的精确查询。每个前缀最多
一次条件结构试探，reject 可另作一次持久传播；terminal 零试探。

精确求解器输入只有原始 separator 两端异名、初始化锚点、相应实际 commit，
以及正在离线核查的明确临时文字。桥不产生异名约束，点接触不作共边。
不把 derived states/EQ/NEQ 或待检禁配当作原始 oracle 前提。

- 检查所有 before 的 E_G(S)；commit 检查 E_G(S′)，直接判断有解→无解转移。
- reject 对被拒文字核验 UNSAT，after 的真实承诺仍为 S。
- 对 before/trial/after 的所有新一元及无向二元删除作精确核查。基准为旧
  seed.base.outcome 的矩阵，在相应实际／临时前提下过滤后，与该 phase 最终
  矩阵比较。与已固定文字直接冲突的组合不冒充结构新增删减。
- 多个 phase 的重复义务与去重后的精确查询数分开记录；SAT 删除保存为不健全
  证据，unknown／资源耗尽不记为 UNSAT 或通过。保留并验证基础与实际提交后
  的完整 SAT 见证在相应矩阵中仍被保留。
- 另外比较该 phase 的 structural_outcome 与 joint closure，报告完整二元
  关系带来的额外候选／色对删除。普通提交引起的邻接传播不计为新增禁配收益。

允许离线对照旧下一事件，但不能把旧选择输入到新生产器，也不能把旧事件
数量冒充新事件数。saved check 重放完整新证书和保存精确证书，不重跑生产器
或 solve_exact；必须重算统计、来源与覆盖，不能只信 passed 标签。

## 资源、保存与复现

- 单 worker，36 个声明父状态；最多 24 次新条件试探，最多 24 次 reject 后
  的持久结构传播。任何数量变化须停止核查清单，不静默过滤。
- 每个精确查询 node_limit=200000。每 scope 软上限1200秒、run软上限3600秒；
  仅在调用边界检查，不保证抢占单次调用。
- 逐 scope 输出结构／离线／复查进度。中断或失败保存已完成的分片及证据，
  不冒充完成；新输出拒绝覆盖，重试另取唯一文件名。
- 测试过程需要旧原子写入的硬链接权限；如沙盒拒绝 os.link，仅调整本次
  执行权限并保留失败日志，不改冻结实现或系统配置。

```powershell
python -X utf8 scripts/validate_quaternary_nogood_step.py prepare --output outputs/quaternary-nogood-step-manifest-2026-10-09.json.gz
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-nogood-step-2026-10-09.json
python -X utf8 scripts/validate_quaternary_nogood_step.py run --manifest outputs/quaternary-nogood-step-manifest-2026-10-09.json.gz --output outputs/quaternary-nogood-step-2026-10-09.json.gz
python -X utf8 scripts/validate_quaternary_nogood_step.py check --manifest outputs/quaternary-nogood-step-manifest-2026-10-09.json.gz --report outputs/quaternary-nogood-step-2026-10-09.json.gz --output outputs/quaternary-nogood-step-check-2026-10-09.json
```

成功分层报告：单步接入正确、实际新提交在这些输入上可延拓、额外拒绝／候选
收缩是否出现、完整新路径是否运行。未出现额外收益时照实报告，不因本轮通过
而宣称稳定提速、一般可延拓性、算法完备、四色新证明或文献原创性。
