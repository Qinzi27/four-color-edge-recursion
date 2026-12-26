# 三点接口的树分解拼接 · 2026-12-23

**Static test.** Compare the lossless join of exact ternary transfer tables with
first replacing each table by its own three exact pair projections. All graphs
are abstract. There is no drawing, dynamic coloring run or claim of failure of
the frozen solver. No existing algorithm changes. Matching an entire separator
tuple is necessary because separate coordinates can have different witnesses.

## 输入和预测

固定两张抽象异色图。$Q=\{1,3,4\}$，公共变量 $v,w$ 及每个中心 $x_i$
取列表 $Q$。第一例 $i=0,1$，第二例 $i=0,1,2$。各 $u_i$ 的原始列表
依次是 $\{1,3\},\{3,4\},\{1,4\}$，没有单值锚点。第 $i$ 个星形内
$x_i$ 仅邻接 $u_i,v,w$。外部真边为 $vw$ 及全部 $u_iv$。按编号顺序将
袋 $\{u_i,v,w\}$ 接成一条链，奇数袋故意逆序存放。外部真边不由同袋关系自动产生。

星形独立投影保留没有耗尽 $Q$ 的三元组。每个局部二元投影都是列表直积。
特别地，若 $v,w$ 不同，则它们的二元颜色集合与 $u_i$ 的二元列表在三色
集中必有交，令 $u_i$ 取交集中一色即可。其余两对固定时可令剩下的
公共变量等于另一个公共变量。对照组在此阶段换成二元投影，两组随后
才共同加上外部异色边。若先吸收外部约束再投影，实际关系可能已不同。

全图由 $u_i\ne v,w\ne v$ 及星形必有 $u_i=w$。于是两星例只允许
$w=3$，$v=1,4$，两个中心都只能取 $Q$ 剩下的一色。三星期望无解，
因为三个列表的交集为空。二元对照在两例都允许 $v,w$ 所有六个异色组合。
检查 $w=1$ 只统计已得见证数，不将其作为星形原始列表重算。本实验比较
静态约束表的拼接，未给定具体历史或在线选择，也没有使用无解输入否定整图可四色性。

## 审计与复算

- [树上拼接](../scripts/ternary_bag_join.py)验证袋大小、树、连通出现、
  变量与关系覆盖。先从叶向根，再从根向叶，在整份交集投影上半连接。
  从第零袋开始逐袋选字典序最小匹配行。另验三种不合法分解被拒及空交集传播冲突。
- [实验入口](../scripts/verify_ternary_bags.py)先冻结输入、协议和程序的 SHA-256。
  标准库，无随机种子、取样或置换归并。每阶段软限 60 秒，例间检查。每例
  最多 5,832 个原始色字，实际上界依次为 $3^4\cdot2^2=324$ 和
  $3^5\cdot2^3=1,944$。封存全部候选后才启动离线核查。按原始列表
  笛卡尔积逐一检查真边，独立复算局部星形及其二元表，并直接枚举外部
  放松问题。核对两组全部袋行、见证和可满足性。资源不足记未知。
- 从项目根目录按顺序运行。所有结果独占新建，重跑整套时对三条命令使用
  相同的新 --stem 名称，只复核已存记录时使用 check --output 指定新报告。

~~~sh
python scripts/verify_ternary_bags.py prepare
python scripts/verify_ternary_bags.py produce
python scripts/verify_ternary_bags.py check
~~~
