# 八面体二元缺口的定向复核 · 2026-12-23

**Targeted follow-up.** This deliberately reuses an observed gap census.
There is no independent holdout, trajectory, new choice rule, or estimate
of the general efficacy of a propagator. The tested full graph has 12 sides.

## 选择依据和预期

[先前静态报告](../outputs/octahedron-pins-2026-12-23.json)的 SHA-256 为
`fc8a52afb375af91747a0f4aa928ffd84c8ffe138ef1f411024c9dbb8eaa5d9e`。
其中五点普通 PC 在 19 个有解列表类中保留了无支持的二元值，共代表
136 套显式承诺。预先指定以下 19 个类，各用字典序最小的承诺代表。
沿用 r=2、p_r=1，再固定 p_h=2，环 a,b,c,d 的核心点不固定。其余限制为

1. 一个也不加。
2. 分别取 a、b、c、d 的一片叶，固定为 1、3、4 之一。
3. 分别取对面两叶 a,c 或 b,d，固定为同色 1、3、4 之一。

共 1+4×3+2×3=19 类。未加限制的每个环点的叶可以自由或固定 2 而不改变
核心列表，代表一律取自由。故权重和为 16+12×8+6×4=136。核对 19 个
元组互异、每个都在普通五点 PC 下有缺口，再与已有完整普查总数比较。
该权重只针对核心列表。12 点系统仅实际运行 19 个代表。

## 冻结、运行、独立复核

使用 [几何清单](../outputs/octahedron-trajectory-2026-12-23.plan.json.gz)第 27 号
末图中的真实接触文档，只替换原始锚点，不输入导出后的颜色或域。清单
SHA-256 为 `fdb7700047afbcfad35e6f29262565942e91b1177ded4a1593461dd51ac6b45b`。
核对 12 个全局身份、18 对原始异色邻接和空额外限制。几何适配共享先前
Node 导出与审计，不重作平面化。用父清单绑定旧源码，另存程序、协议、
输入及离线程序哈希。19 个完整输入在任何新传播前保存。

每例按顺序分别调用冻结的 propagate_contacts 和 propagate_owned_contacts。
后者包含条件菱形等结构规则。保存全部 38 份输出，读回后才进入独立复核。
两种模式都只作闭包，不作实际承诺、不作组合试探。独立复核先重放各自
的证书，再仅按原始边和锚点枚举，每例最多 4^5 个未锚核心色字，并为
合法核心遍历最多 4^4 个未锚叶色字。比对全部 12 个一元和 66 个无向二元
投影及其转置，另存五个核心点内的差异和条件菱形等式。原始位号
4(i−1)+j−1 对应有序颜色 (i,j)。只检验这批输出是否精确，不归因于单条
规则。没有调用其他实验的求解结果进行选择、救援或删减。

单进程标准库 Python，每阶段软限 180 秒，例间检查。无随机种子和颜色
置换约简。超限、内存不足或未完成不得计为通过。出现差异保留原始输入、
完整输出、对照矩阵和见证。按同一前缀独占新建，不覆盖。复核可指定
新报告文件名。

```sh
python scripts/run_octahedron_gaps.py prepare
python scripts/run_octahedron_gaps.py produce
python scripts/check_octahedron_gaps.py --output outputs/octahedron-gaps-2026-12-23.check.json
```
