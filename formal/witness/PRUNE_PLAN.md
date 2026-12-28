# 局部剪枝复核 · Independent local pruning checks

在仓库根目录运行 `python3 -B -O formal/witness/prune_oracle.py`。只使用 Python
标准库，全部输入在内存中生成。成功时向标准输出写一条 JSON。差异会引发异常，
优化模式也保留全部检查。程序不读取 C++ 源码、旧输出、外部证明数据或 Lean 文件。

## 哪些局部改色会失败

文稿色号为 1 至 4，框色为 2。Lean 的 `Fin 4` 从零编号，文稿色号减一即得
Lean 色号。程序的 K 区分两种指定调色板，两种完成都可用全部四色。根据
`Strip.Prune.changed`，极小棋盘释放一个指定点后，存在使它改色的合法完成。
否则释放解仍满足原指定，与原棋盘无解矛盾。局部只保留部分约束，任何全局
改色都能限制到这些约束。局部找不到改色时可排除此棋盘。

1. K=3 的指定色为 1、3、4。临框指定点原色为 c，另两个指定邻点色为 a、b，
   都与 c 不同。共有 3 × 2 × 2 = 12 个有序三元组。逐一试四种新色 x，要求
   x 避开 c、a、b 和框色 2。六个 a ≠ b 的三元组均失败，其余六个都有选择。
   这是 `Strip.Prune.frame` 的局部条件。若允许邻点取框色，此计数不适用。
2. K=4 的指定色为 1、2、3。中心 u 固定未覆盖，按北、东北、东、东南、南、
   西南、西、西北的顺序，穷举每处三个指定色、树格 X、未覆盖格 U，共
   5⁸ = 390625 串。剔除环上相邻同色指定，含末位与首位。保留 153634 串。
   不再按树的可实现性筛选。X 和 U 保留为两种符号，均未指定颜色。
3. 每个正交邻点 z 若已指定，分别尝试释放。令 x 为 z 的新色、y 为 u 的色，
   枚举 4 × 4 = 16 对。要求 x 异于原色及与 z 相邻的两个对角位置上的指定色，
   y 异于其余三个正交位置上的指定色，并要求 x ≠ y。未指定位置和环外格
   不增加限制。相同输入复用已穷举的结果。四个方向逐一比较失败与以下条件
   是否等价。其余三个正交位置恰用 1、2、3，两个对角位置均已指定且异色。
   此时 y 只能为 4，两个对角指定因与 z 相邻而避开其原色，故 x 被迫回原色。
   这对应 `Strip.Prune.hole` 取文稿缺色 4。

## 调色板与五位编码

同时保持框色 2 和缺色 4 的置换只有恒等和交换 1、3。每个保留串分别用两种
置换检验，共 153634 × 2 = 307268 次。这是带置换的计数，同一串可被重复计入，
没有按置换取商。对每次检验，先用原色序列的上行和中行生成压缩码，再用
改名后的中行左右指定与下行解码。局部穷举与文稿判据逐方向比较，压缩码
只比较四方向中是否至少有一个失败。

对应 `scripts/odd_gap/ring.cpp` 的 `rule`、`coded` 及
`scripts/odd_gap/geometry18.cpp` 的 `colors` 中 K=4 的 U 检验。以下摘要
记录比对时的源文件版本，复核脚本自身不依赖这些文件。

| C++ 文件 | SHA-256 |
|---|---|
| ring.cpp | 4dd6291ff4861ab7cb598a08f4fe6352e4072927ef4630d4002b0c8ea7743454 |
| geometry18.cpp | ae8565f215d72fea231039b8ad81ce904a1f50367c5656e359d6804ea7848779 |

C++ 内码把文稿色 1、2、3、4 依次写成 0、3、1、2。交换文稿色 1、3 即交换
内码 0、1。树格和未覆盖格取 7 和 15。压缩重建只使用色的相对次序与位置。

- 当北、西、东任一格未指定时，不会用到剪枝，普通 U 码为 15。
- 西、东同色且与北异色时，存在的上对角指定必取第三色。码 8 至 13 记录
  两个上对角是否已指定，以及第三色在改名后两个可选色中的下标。
- 西、东异色时，令第三色为 t。西北指定在有序对（东色，t）中取编号 1 或 2，
  未指定取 0，记作 L。东北对应（西色，t），记作 R。若北色为 t，
  则码为 16 + L + 3R。上对角与北相邻，故此分支 L、R 只能为 0 或 1，
  实际码为 16、17、19、20。若北色与一侧相同且该侧上对角已指定，
  用 25 至 28 区分侧别和编号。此时两个上对角均指定且异色时优先用 29。
  未触发相应条件时仍用 15。解码只接收压缩结果与改名后的五个格子。

恰有 0、1、2、3、4 个方向失败的次数依次为 305996、1248、24、0、0。
拒绝 1248 + 24 = 1272 次。若按失败方向计则是 1248 + 2 × 24 = 1296 次。
脚本同时检查总数、逐项一致性和可达的 16 种局部码。

## Scope and limits

The oracle exhausts the neighbourhoods and both palette permutations. It
compares a two-cell recolouring search with the directional rule and a
separately written model of the five-bit test. Acceptance leaves a global
completion undecided. The script does not execute the C++ implementations,
check the separate short-height scan in finite18.cpp, validate full-row
packing, prove scan coverage, or certify an upper bound. The Lean proofs
of the local implications have a separate kernel check.
