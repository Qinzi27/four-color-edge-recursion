# 在 Mac 上继续 4color · Research handoff

当前问题是固定边框四色格图的极小不可延拓预着色。H₂ 和 H₃ 限制的是指定点使用的色数，补全时始终允许四种颜色，周界格禁止使用框色 2。

## 先读哪些文件

1. [奇数高度精确差值](ODD_GAP-2026-12-24.md)和[五个验证程序](../scripts/odd_gap/README.md)。三、六、九、十二列已有计算机辅助证明。十五、十八列仅有部分精确值和一般下界。
2. [双色冲突与连通支配数](GRID_GAP-2026-12-24.md)和[第三种指定色的收益](GRID_GAP_PALETTE-2026-12-24.md)。保留早期猜想、反例和适用范围。也可打开 [GridGap.pdf](GridGap.pdf)、[PaletteGap.pdf](PaletteGap.pdf) 和 [GridGap.html](GridGap.html)。
3. [三点接口](TRIPLE_INTERFACE-2026-12-23.md)、[联合约束](JOINT_GUARD-2026-12-23.md) 和 [Ore 图研究](../research/ore/README.md)。另有 [Ore 稿 PDF](../research/ore/OreCriticality.pdf) 和 LaTeX 源稿。
4. [主线工作记录](../NEXT_STEP.md)和[十月证据恢复说明](OCTOBER_EVIDENCE-2026-12-22.md)。

## 在新会话中接续

在 ChatGPT 的本地项目工作区选择本仓库根目录。若只连接 GitHub，可先看上面的研究稿和代码。涉及本地运行时，需要让会话能访问已克隆的文件夹和终端。

> 继续 4color 项目。先阅读 AGENTS.md、docs/MAC_HANDOFF.md、docs/ODD_GAP-2026-12-24.md 和 scripts/odd_gap/README.md。核对现有构造和上界，再研究十五列、十八列的奇数高度差值。优先寻找反例，检查指定中是否含框色，并区分已证明结论、数值实验和猜想。保留冻结证据，给出可复现的验证和原创性检索。

## 最小环境检查

在根目录使用 Python 3.12 和 Node.js 20 或更新版本。以下命令不改动冻结输出。

```sh
git rev-parse HEAD
python3 --version
node --version
node scripts/odd_gap/witnesses.mjs
python3 -m unittest discover -s tests -p 'test_grid_gap.py' -v
python3 research/ore/verification/replay.py
```

完整 Python 测试依赖见 requirements-research.txt。历史大文件按原字节保留，通常无需展开。若要复跑十月实验，先执行 `python3 scripts/pack_october_evidence.py verify`，再按恢复说明操作。原始压缩环境为 Python 3.12.14 与 zlib 1.3.2，压缩实现不同会导致逐字节校验失败。

## 待验证的猜想

令 n=3k。猜想奇数高度下 (H₃−H₂)/m 的极限在 k 为奇数时等于 1，在 k 为偶数时等于 2/3。前四个宽度与此相符。一般情形尚无证明。有限核验也不构成新的四色定理证明。
