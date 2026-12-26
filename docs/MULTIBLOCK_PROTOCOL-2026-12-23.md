# 双三点块条件化核查 / Two three-port blocks

2026-12-23。此组只检查几何、静态指定、反事实试色和缓存。没有自动落色策略，不推断状态在任何线上算法可达。两个程序均不得调用离线枚举取得任何选择。使用标准库和已有几何导出器。无随机性、无颜色对称性合并。各阶段软限 180 秒，Node 60 秒，单次 DFS 不超过 1,000,000 次前缀访问。中断、超限、无证书均算未完成。只允许新输出路径。

1. 运行 python scripts/multiblock_audit.py plan，冻结 900×600 的 26 笔地图、全部 27 个有序前缀、源码及输入散列。先画分隔两个立方体的两段折线和小块的外缘，再画小块、大块的内方框和四条接线，最后画两个三角小面。按每一步已画的端点切分，独立用整数交叉检验与欧拉计数核对。末图为两八面体对偶块，两个框锚为各自一极 r=1,R=2，圈序 abcd 与 ABCD，内极 h,H。跨边为 rR、aA、bB。口袋 x 接 a,h，X 接 A,H。
2. 运行同脚本 produce。固定末图，在全部 12 个非锚点上列出空指定、所有一条、两条指定。另在 cdAB、CDab、cCxX 上各取全部四点色词，在 abhABH 上取全部六点色词。按上述顺序，每个作用域按 1,2,3,4 乘积顺序查询。最后另做逐点加入 c=3,d=4,A=3,B=4,x=1,X=3 再按相反顺序撤销。包括重复记录。在同一计划下对比旧 evaluate 无界缓存、新会话容量 128，以及以反序重放含撤销记录的新会话容量 1。保留新会话局部表、所有存活袋行、重编序列、外部见证和完整条件结果摘要。旧版及逆序记录与新会话逐项相等才通过。
3. 单独运行同脚本 check。先验证封存清单。直接从原始左右面枚举整图和每个诱导块的合法四色。逐问核验每张局部表、每张袋表、可行性、非空见证、预期重编记录。独立分类只保留 aA 或 bB 一条跨边分别可行而合取无解的案例，记录第一份。手推例 c=3,d=4,A=3,B=4 另检查逐条删除、逐条断跨边的证据。控制中删掉的共边仅属于抽象约束。
4. 复跑给各阶段统一添加 --stem outputs/新名称。结果为定向有限测试，计时仅描述固定历史，不估计总体加速率。

English scope. The two real modules have disjoint interiors and three ports each. The new bounded memo compiles on private hard pins only, then filters the port columns. An independent enumerator verifies every local and global projection on the sealed query list. Edge-deletion controls are abstract. No online trajectory or claim of priority is involved.
