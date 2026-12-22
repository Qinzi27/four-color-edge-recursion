# 完整二元关系的连续状态链：预声明有限检验协议

日期：2026-10-09。研究发起思路属于 Qinzi27。

本轮从上一轮单步事件的真实输出继续，允许第二步及后续步骤继承完整关系
矩阵。保持同一原图、真实承诺单调增加及拒绝证据，不回到旧归档状态。只在
声明输入和预算内测试；不把有界终止、有限完成或非冲突当作一般完备性。

## 来源与输入冻结

保留旧 single-step manifest 的全部 334 项来源原始字节。新增下列六项
Python 文件和本协议，共 341 项正式来源，在正式新链计算前记录 SHA256：

- `scripts/quaternary_nogood_chain.py` 及对应测试；
- `scripts/check_quaternary_nogood_chain.py` 及对应测试；
- `scripts/validate_quaternary_nogood_chain.py` 及对应测试。

开发单元夹具与正式数据分开，结果文档、NEXT_STEP 和后补汇总审查不属于
341 项数学来源。输出文件拒绝覆盖，重试必须使用唯一新文件名。

绑定 2026-10-09 single-step 的 manifest、report、producer index、saved check
及全部 36 个新事件分片，连同它们所依赖的旧历史／几何字节。每条链的 seed
为该分片保存的完整单步事件；种子证据由旧独立 checker 重新核验。根 scope
仍由原始归档独立裁剪并全文绑定，不能仅信任摘要或 passed 字段。

输入保持原 36 项顺序：6 个相关几何变体、12 个场景，每图 11 侧、19 对
真实去重共边邻接；24 个单步后未定状态、12 个旧终态。3 种带原 side ID
的邻接表示不等于 3 个独立图族。没有随机抽样、图同构或颜色对称商去重。
不依据旧 oracle、是否有禁配、后续成功与否筛选。这是开发延续检验，不是
未见图族盲测，也不重做旧 690 次组合学习试探。

种子已包含的 24 次上一轮新提交不计为本轮事件。各链可能来自同一输入的
重叠历史前缀；统计新完成续跑时，与 12 个已有完整终态分开，不能把多个
相关续跑相加当成独立图数或从原始输入重新生成的完整新路径。

## 状态、事件及归纳核查

新接口 `continue_low_color_chain(seed_step, step_limit=...)` 保存一次完整根种子
和一个平坦事件列表。每个状态含 document、完整 relations、domains、status
及实际 commitments。种子为 terminal 时从已证 parent 重建初态，否则从已证
seed.after 重建。不能将这些新状态伪装成旧 triangle history scope。

每个新事件按以下语义执行：

1. 只在当前状态 underdetermined 时执行；用当前域、原几何调度选面，再取
   该面的最小候选颜色。不能读取原归档未来事件或目标配色。
2. 对当前完整矩阵按候选文字作条件投影，保留所有二元禁配；从当前文档和
   对角候选重建四位状态，再加入这一个临时 anchor，运行冻结结构传播器。
3. 将条件投影与结构结果逐格取交并闭包，保存全部来源、轨迹及结果。
4. 若试探冲突，拒绝该色。从事件前状态重新构造补集候选，保留原真实承诺，
   不继承失败试探的 anchor 或其它临时后果。下一事件可从该排除状态继续。
5. 若试探未冲突，提交一个实际承诺，after 必须完整等于 trial；未完成配色
   时仍记 inconclusive，不能把结构未反证当作全局可延拓证明。
6. 以 after 的文档、完整矩阵及真实承诺作为下一事件前状态。每步必须减少
   候选总数 `mass = sum(len(domain))`，关系位不能增加，不能复活已排除颜色。

同一原始 G 上，从种子的保解证据开始逐步核查。commit 使实际前提由 S 变为
S'，且 G∧S' 蕴含 G∧S，故已有禁配仍有效；reject 的完整条件反证消去临时
文字，仅保留获证排除。归纳核查涉及全文、每步状态和承诺，不以哈希代替。

独立 chain checker 不导入新生产器，也不调用结构检测器或 exact solver。
用文字颜色对集合重建投影和交集，重建 trial/reject 文档，并复用旧独立
结构／闭包证书审计。初态、每步前后、最终状态、事件顺序及停止原因全部
重算；只允许 solved、conflict 或 step-limit-exhausted。几何解析与调度约定
仍共享冻结 helper，独立边界需在结果中说明。

每个事件至少减小 mass 1，且 mass 非负，这是实现状态变化的进度条件。
正式每链最多 44 次新试探（11 侧的四名总数上界），最多 1584 次新事件；
达到预算仍未定则记录未完成。这个界及强制预算不能推出所有输入都能成功
配色；冲突停止也不说明原图不可四色。

## 专项与正式离线核查

专项覆盖多步连续性、0／1／多步预算、终态零调用、拒绝后继续、候选不能
复活、漏事件／乱序／回退到种子、完整二元限制跨步继承、承诺或来源篡改、
bool／float 类型混用，以及禁用生产器／oracle 后重放保存结果。用 n=1..3
全部 11 个带编号简单图枚举原始赋值核查相应真实前提下的保解。大型抽象
正负对照只检验证书和状态逻辑，不冒称全赋值穷举或平面母线历史可实现。

正式执行前运行全部 unittest 和项目 validate。全部 36 条新链与完整生产
索引保存后，才开始任何新的精确查询，不允许根据精确答案修改决定或救援。
oracle 只接受原始 separator、初始化锚点、累计真实承诺和明确查询文字；
桥不产生异名约束，点接触不作共边，不输入 derived states/EQ/NEQ 或待检禁配。

- 检查每条链 initial，以及每个实际事件 before／after 的原始 E_G(S)。
  对 commit 定位第一项 SAT→UNSAT，保存此前见证、选择依据和无解证书。
- reject 另核查试探文字在原始前提下 UNSAT；拒绝后真实承诺不得变化。
- initial 矩阵相对旧根 seed.parent.base.outcome 检查新一元／无向二元删除；
  每个事件 trial／after 相对其紧邻 before 矩阵检查新删除。比较时按该阶段
  实际／临时文字过滤，直接违背已固定文字的组合不计新增推理删除。
- 每个 actual prefix 的 SAT 见证要在相应完整矩阵中保留，不能只检查对角域。
  同一 scope 内按完整原始 anchors 去重查询，所有带事件和阶段标签的义务
  仍保留；重复阶段义务数不等于独立删减、输入数或数学覆盖。
- 每事件另比较 structural_outcome 与最终联合矩阵，单列联合额外删除及
  拒绝，普通落名引起的邻接传播不能冒充禁配增益。该比较使用相同投影域及
  候选文字，不自动等于从原始输入做完整消融。
- `prefix_audit_passed` 与 `completed` 分开：预算耗尽但已查前缀安全，仍不
  是完整续跑成功。unknown／资源耗尽不算 UNSAT 或通过。report 的 complete
  可表示全部声明实验已保存，数学完成状态需逐链及汇总另列。

saved check 使用保存精确证书与完整新事件，不重跑生产器或 solve_exact；
重新核对来源、查询覆盖、状态链、统计及逐步结论，不能只信标签。允许另做
后验旧未来序列对照，但不能输入生产器，也不能把前轮已产生事件计为本轮。

## 资源、保存和命令

单 worker。每个 scope 的结构阶段、离线阶段分别软限 1200 秒；正式 run
软限 3600 秒。每条精确查询 node_limit=200000。仅在调用边界检查时间，
不抢占单次调用。逐 scope 输出进度；中断保存已完成分片与已完成离线证据，
明确 incomplete。旧测试的 os.link 权限问题仅调整本次执行权限，不改源码
或系统设置。源码和输入开始／阶段结束核对；允许只读解析缓存，不缓存未经
核验的推理结论来替代状态证明。

```powershell
python -X utf8 scripts/validate_quaternary_nogood_chain.py prepare --output outputs/quaternary-nogood-chain-manifest-2026-10-09.json.gz
python -X utf8 -m unittest discover -s tests -v
python -X utf8 scripts/validate.py --output outputs/validation-nogood-chain-2026-10-09.json
python -X utf8 scripts/validate_quaternary_nogood_chain.py run --manifest outputs/quaternary-nogood-chain-manifest-2026-10-09.json.gz --output outputs/quaternary-nogood-chain-2026-10-09.json.gz
python -X utf8 scripts/validate_quaternary_nogood_chain.py check --manifest outputs/quaternary-nogood-chain-manifest-2026-10-09.json.gz --report outputs/quaternary-nogood-chain-2026-10-09.json.gz --output outputs/quaternary-nogood-chain-check-2026-10-09.json
```

分别报告接入正确性、每步实际可延拓性、有界续跑完成、额外推理收益和运行
成本。零收益与未完成照实保留；通过本批不建立一般完备性、稳定性能优势、
四色新证明或原创性结论。未参与开发的合法输入另立后续冻结批次。
