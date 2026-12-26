# 十二面体笔序上的冻结决策核查 / Frozen decisions on dodecahedral prefixes

本轮在运行前固定单一历史的全部 31 个前缀，笔数 0 到 30，依次独立初始化。
坐标、笔序、合法性与几何锚点见 COVERAGE_BARRIER_PROTOCOL-2026-12-23.md。
只取框外面 1、框内贴边面 2，无额外预着色。此前静态宽度与着色存在性研究
已做过，因此这是指定压力例，同一历史上的前缀有关联，不作为独立盲测或概率估计。

按 prepare、produce、check 的顺序分别执行 python scripts/barrier_decisions.py
加阶段名。复跑另加 --stem outputs/新名称。预先散列来源、各输入及几何档案。
无随机性。每阶段 600 秒软限，几何子进程 60 秒，每次独立 DFS 最多
1,000,000 节点。未封存、中断、超限均无结论。拒绝覆盖。

1. 重新导出并逐项比对原始几何。生产阶段只调用冻结 solve_ablation，
   模式 off，每例 step_limit=32，无救援。输入与按笔数排序的完整输出
   查回后封存索引。不读旧着色检查、不作精确查询。
2. 离线阶段先验索引并重建几何。调用 check_octahedron_trajectory.audit_case。
   原上限 10 个自由面，本例末图 13−2=11，因此只在独立检查进程临时替换枚举器，
   复制原构造函数，唯一逻辑变动为上限改至 11，投影、比较及回放均沿用原实现。
   对每例按原面顺序枚举至多 4^11 个词，锚点固定、不再按颜色对称约简。
   仅双端已赋且同色的原始异面共边可剪枝。对每个实际或假设前提筛选全解，
   比较域与二元矩阵，另核查 DFS 证书。缺失为错误，多余支持另计。
3. 初始与每次承诺前后分别检查有解性，记录候选、真支持、见证及首次丢解。
   拒绝、假设和被动单色不算承诺。逐例复核最终全着色、承诺和共边限制。
   全部解出且无丢解、无错误删减才计通过，过宽支持不计作错误删减。
   核查共享几何及回放代码，精确搜索只用原始共边和承诺。

This is one fixed history, all 31 prefixes, with two frame pins and no seed.
Production sees geometry only. Seal all off-mode trajectories before offline exact
enumeration and certificate checks. Only the offline enumerator's size guard
increases from ten to eleven free faces. Record excess separately from loss.
A positive result covers this history alone and asserts no universal completeness.
