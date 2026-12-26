# 奇数高度的差值验证 · Odd-height strip checks

从仓库根目录运行，使用 Node.js 20 或更高版本，无第三方依赖。原始数学定义、上界证书及取等证明见[研究稿](../../docs/ODD_GAP-2026-12-24.md)。这些是指定色预算下的计算机辅助结果。

## 快速复核

```sh
node scripts/odd_gap/witnesses.mjs
node scripts/odd_gap/short-strips.mjs
node scripts/odd_gap/upper.mjs
node scripts/odd_gap/geometry9.mjs
```

| 程序 | 对应内容 | 核对项 |
|---|---|---|
| witnesses.mjs | 程序三，原格图穷举和独立树标号 | 234 个实例，35,302 次单点删除，200,841 次递归调用 |
| short-strips.mjs | 补充程序一，转置棋盘 | 每行是高度、宽度、H₂、H₃、差值。最后另验 9×18 的 104 点构造 |
| upper.mjs | 程序一，行状态及势函数 | 九列高 39 的二色上界 192，5×12 的二色上界 26 |
| geometry9.mjs | 程序二，九列的几何和标号联合枚举 | 阈值 17，压缩后 3,851 个状态，25,182 条边 |

## 完整十二列复核

```sh
node --max-old-space-size=4096 scripts/odd_gap/upper.mjs --full
node --max-old-space-size=8192 scripts/odd_gap/geometry12.mjs
```

第一条加入十二列二色势函数计算，应有 683,306 个状态，余类上界为 −16、6、−32。第二条是补充程序二，先核查 9×18，再计算十二列的 33,806 个压缩状态及 265,899 条边。完整映射在 K=3 的第 12、14 步以及 K=4 的第 10、12 步分别相等。K=4 表示三种指定色中含框色 2。

脚本输出到终端。比对完整映射和逐边不等式是上界证明的一部分，有限的删除测试用于核查实例。超出资源限制或运行中止均视为未完成。十五列、十八列的一般奇数高度公式仍待研究。

Run from the project root. No npm install is required for these five scripts. The two larger checks can use several GB of memory. An interrupted computation gives no conclusion.
