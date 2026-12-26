# 双锥及挂树的三点传递表 · 2026-12-23

**Static audit.** Compile all triples on four fixed labelled abstract graphs,
including internal tree vertices and multiple terminals with a shared root.
No online solver, geometric exporter, random sampling, decision history,
or color symmetry quotient is used.

## 算法与固定对象

[三点编译器](../scripts/three_port_transfer.py)在每个附树上自底向上求根列表。
对点 $x$，候选 $a$ 必须属于原始列表并满足本次硬指定，且每个孩子 $y$
的可行色集都存在异于 $a$ 的值。孩子子树没有额外跨边，故可各自实现。
按子树大小归纳可知根列表精确。先固定 $r=t$，按未加终端值时的根列表建立
一份[核心投影](../scripts/rim_projection.py)。若 $r$ 的列表变空，全表为空。

每个终端三元组只在涉及的树中同时加入指定值，再求这些根的可行色集。
从中挑出的根颜色必须共用一个核心见证。除固定极 $r$ 外至多三个根，
故至多检查 $4^3=64$ 个根组合。核心投影接受其中一个，便能独立补齐
受约束和未受约束的各树。任何原始全解也必给出这样的根组合。若两个
终端同根，必须在同一棵树中一起计算。输出为有序变量名和可行行，
可用作 [join_bags](../scripts/ternary_bag_join.py) 的一份约束。

圈依次为 $abcd$ 或 $abc$，双极为 $r,h$。只有辐条、圈边与所列亲子边
是原始异色边。未列列表为四名全体，数字连写表示集合。

1. 四圈，$t=2$，$b$ 接叶 $p_b$。可在对偶三角形 $hab$ 内挂叶，故
   $h,a,p_b$ 可同处一面边界。考察 $(1,3,4)$。当 $h=1,a=3$ 时 $b=4$，
   $p_b$ 不能取 4。若 $h=t$，有三种 $a$，给定任意 $p_b$ 都能补全。
   若 $h\ne t$，有三种 $h$、两种 $a$ 和三种 $p_b$。故联合支持
   $3\cdot4+3\cdot2\cdot3=30$ 行。两两拼接预期多六行。
2. 四圈，$t=2$，各圈点列表 134。$r,b,h$ 各接孩子 $p_r,p_b,p_h$，
   列表为 13、124、24。$p_b$ 再接两个孩子 $s,z$，列表为 12、23。
3. 三圈，$t=3$，链 $a,p,s,z$ 的列表依次为 12、23、12、14。
4. 四圈，$t=2$，$r$ 仅接一片额外叶 $p_r$，叶固定为 2，检验空关系。

## 证据与复算

[实验脚本](../scripts/verify_three_port_transfer.py)先绑定协议、程序、核心
程序、固定输入及各自 SHA-256，规范 JSON 为按键排序的紧凑 ASCII 字节。
对每个输入按标识排序枚举全部不同三点集，不枚举其排列，每组三点表
遍历 64 个四名赋值。每例最多 11 点，最多 165 个三点集。全部四例封存
后，另行读取原始边表和原始一元列表，逐字遍历直接检查所有真边，
投影所有合法赋值，逐行检查两方向包含。记录两两拼接多余行数、
首例目标的三份不同见证及全部合法字的哈希。每例最多 65,536 个原始
列表色字，每阶段软限 90 秒，例间检查。超时或内存不足记未知。
同面性只作组合嵌入说明，未生成实际画线历史。

~~~sh
python scripts/verify_three_port_transfer.py prepare
python scripts/verify_three_port_transfer.py produce
python scripts/verify_three_port_transfer.py check
~~~

重跑三步时均给同一全新 --stem 文件名前缀。仅复核已有证据时给 check
追加 --output 和未用过的输出路径。各文件独占创建。
