# 联合支持规则的静态穷举 / Static joint-support checks

2026-12-23。执行[联合核查方案](JOINT_GUARD_PROTOCOL-2026-12-23.md)第 5 项的小图部分。无随机性。不使用在线决策、完整解引导、选色救援或几何推断。只检验原始共边接口和 JointGuard.condition 对已给定承诺的处理。

1. 每阶 n 从 0 到 4。标签按 S0,S1,… 输入，各无序点对按输入位置的字典序编位，低位在前，依次取每个边掩码。初始无锚，全部简单图数为 1+1+2+8+64=76。对每个图只建一个缓存，从字典序最小的全零字开始遍历 {0,1,2,3,4}^n，最后一个位置最先变。0 表示不指定，1–4 表示硬指定。图和指定的不同组合为 1+5+2×25+8×125+64×625=41,056。每图最后再清空指定两次，第一次检验回退，第二次要求消息无更新。空图的额外两次都是重复输入。每种赋值均保留原标号，不归并色名。
2. 附加六份合法文档分别是桥与点接触、反向重复分隔线、无自由点的可行及冲突双锚、路径单锚、冲突双锚且另有自由点。仅在非锚点上按相同顺序遍历再清空两次。另设恶意格式对照，含同名面、未知端点、重复线编号、桥和分隔线类别互换、额外字段、非空派生状态、非法锚色等。对单锚图的未知面、锚点重写、0、5、布尔值及非字典条件分别检查拒绝，拒绝前后保持同一有效状态且不得触发消息变化。对照对象逐件存入清单。
3. 按预先绑定的原始问题和程序顺序产生完整记录，包含每次总数、各点逐色补法数、域、有序二元支持矩阵（含对角线）和更新信息。生产过程不读取任何离线答案。封存计划、程序和生产档散列后在独立进程复核。复核不导入被测模块，不依赖它的可行色或消息限制枚举。由原始线段左右面直接枚举，遍历单项最多 4^4=256 个实名字，检查真实异面约束及所有硬指定。每个有序点对的颜色 (a,b) 对应第 4(a−1)+b−1 位。核对每个方向消息时，断开袋树的一条边，单独枚举发送侧所有变量。只有首袋在此侧的额外指定参与，真实边按本侧袋集合检查，初锚限制直接从原始边得出。逐行核对交集、补法数与单点事实并集。另验消息支持变而计数不变、重算传播、相同输入缓存静止和由冲突恢复的次数。共享归档读写代码，端点、约束、枚举及局部投影单独实现。
4. 确保清单、原始输入及生产档逐字节绑定。动态程序沿用每块最多 2 个临时点、50,000 个搜索状态、4,096 次试集和 2,000,000 个袋格预算。每阶段软限 900 秒，超限、中断、意外无覆盖或未完成不计通过。输出用全新文件名。按顺序运行 python scripts/guard_rules.py prepare、produce、check。重跑时每阶段同样追加 --stem outputs/新名称。

**English scope.** The 76 labelled graphs cover all 41,056 unanchored graph-and-pin combinations up to four vertices. Reusing one live object per graph exercises replacements, rollbacks and repeated premises. Separate anchor and malformed-input controls are listed in the manifest. Global projections and all directed separator tables are checked by independent exhaustive enumeration after sealing the producer. This is not an online reachability test.
