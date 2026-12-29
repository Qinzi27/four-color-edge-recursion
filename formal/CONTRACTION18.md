# Deleting two rows at width 18 · 十八列的删行证明

We use the [grid definition](Strip/Grid.lean) and the [row charge argument](PLATEAU18.md). A pin is one prescribed cell. Releasing it removes that prescription once, even when the cell has several neighbours in the critical tree. The frame has one fixed colour, the pins use at most three colours and completion may use all four.

## 1. What must be preserved

[ShortConclusion.shrink](extra/Strip/ShortConclusion.lean) starts with an inclusion-minimal obstruction of height $m>127$ and weight $p>12m-10$. [TwentyFour.shrink](extra/Strip/TwentyFour.lean) improves the hypothesis to $m>125$ using the [ten-row bound](ANCHOR_TESTS18.md). [FinalAnchor.shrink](extra/Strip/FinalAnchor.lean) further lowers the threshold to $m>121$ with the residue table. All three construct an inclusion-minimal obstruction of height $m-2$ and weight $p-24$. Thus

$$
(p-24)-[12(m-2)-10]=p-24-12m+24+10=p-(12m-10).
$$

The new board must have no completion, but each single release must allow one. Preserving completion in only one direction, or fixing the colours at a released terminal, could lose one of these properties.

Take a run of 17 consecutive rows of zero charge. Leave its first and last rows in place. Renumber the 15 interior rows $0,\ldots,14$. In each of the six groups $i=0,\ldots,5$ of three columns, the centre is free and the two flanks are pins. In one-based coordinates the centres are in columns $3i+2$. Consecutive groups meet across a pair of prescribed flanks.

## 2. The two-terminal path lemma

For one group let the available centre colours at row $s$ be $\{u_s,d_s\}$ ordered so that $u_s\ne d_s$ and $d_s=u_{s+1}$. The missing pin colour $\alpha$ occurs in each list. The phase records which of the two choices at the first row is $\alpha$. Whenever the shared colour differs from $\alpha$, both lists contain the same two colours. Vertical properness then forces the flanks to swap. [ShortPhysical.input17](extra/Strip/ShortPhysical.lean) extracts these constraints from the actual board. It renames the first two distinct flanks to 0 and 1, the missing colour to 3 and the remaining colour to 2. This renaming is injective.

Take arbitrary exterior colours $x,y$ above and below a column with internal indices $0,\ldots,n$. A proper path fails to exist precisely when

$$
(x,y)=(u_0,d_n)
\quad\text{or}\quad
\bigl((x,y)=(d_0,u_n)\ \land\ \forall s<n,\ u_s=d_{s+1}\bigr).
$$

[ShortChain.forbidden](extra/Strip/ShortChain.lean) proves this by induction. At one vertex both choices have to be forbidden. For the induction step, choosing $u_0$ at the first vertex requires $x\ne u_0$ and a tail from $u_0$ to $y$. Choosing $d_0$ requires $x\ne d_0$ and a tail from $d_0$ to $y$. Since $u_1=d_0$, the latter tail fails exactly for $y=d_n$. The former tail fails exactly if $u_0=d_1$, $y=u_n$ and the tail lists are constant. The two failure conditions are disjoint since $u_n\ne d_n$. Forbidding the remaining first choice gives the two displayed alternatives.

Thus we preserve the initial and final ordered lists and whether every list is the same. Constant lists are equivalent to swapping the flanks at every step. The two actual exterior colours can each have any of the four values.

## 3. Simultaneous shortening

For new row $t\in\{0,\ldots,12\}$ and ordinary choice $c\in\{0,\ldots,11\}$, take old row $t$ if $t\le c$ and $t+2$ otherwise. Choice 12 takes the sequence

$$
(0,1,8,9,4,5,6,7,10,11,12,13,14).
$$

Every sequence starts at 0, ends at 14 and preserves parity. A sequence is eligible when the vertical flanks differ at each step, all phase-forced swaps hold, and an all-swap output requires an all-swap input. The reverse implication follows from parity. Neighbouring choices must keep the facing pins distinct at all 13 rows.

[Truncate.cross](extra/Strip/Truncate.lean) rules out a failure of reachability through groups 1, 2, 3 and 4. All eligible choices in group 1 are reachable. At each successive group include every eligible choice compatible with a reachable predecessor. Failure would make all choices in group 4 unreachable. The [Lean tactic](Strip/PropTrace.lean) asks the bundled SAT solver for hints and constructs a proof term checked by the kernel. [ShortWord.choose](extra/Strip/ShortWord.lean) instantiates reachability by existential witnesses, so the four choices exist together. Groups 0 and 5 always swap and copy the choices of their respective neighbours, preserving the remaining horizontal interfaces.

The extra option matters. [ShortExample](extra/Strip/ShortExample.lean) gives a legal abstract input for which the first three ordinary choices are forced to be at most 8, 5 and 2, successively. No fourth ordinary choice then works. The tuple $(0,12,6,3)$ works. This example concerns the abstract language. Its occurrence on a complete board is not asserted.

[ShortTransfer](extra/Strip/ShortTransfer.lean) chooses one set of indices before quantifying over exterior colours. The path lemma then applies in both directions to all six groups. [ShortRows](extra/Strip/ShortRows.lean) checks the frame and pin adjacencies.

## 4. From a path to a minimal board

1. **Full-row transfer.** The walk fixes its last row. For a terminal centre $z$, first check that it differs from the two final flanks. Exactly two centre colours remain. Forbid the other available one as exterior colour. This forces $z$ and conversely a path ending at $z$ obeys that prohibition. [ShortWalk.transfer](extra/Strip/ShortWalk.lean) combines all six paths. The walk relation is equal for every pair of full rows.
2. **Outside the block.** Factor a walk into a prefix, the block and a suffix. Equality of the middle relation preserves nonextendibility. It also transfers a completion after any release in the prefix or suffix, including immediately next to the block. [ShortOutside.minimal](extra/Strip/ShortOutside.lean) does not fix the released cells.
3. **Inside the block.** For the group containing the released pin, omit its path of centres. A release on the original board, followed by restoration away from the omitted path, supplies an exterior colouring. [ShortRelease.exterior](extra/Strip/ShortRelease.lean) carries the other five paths across with their actual terminal colours. Colour the omitted path from both ends towards the centre adjacent to the selected pin. Each step leaves a free neighbour. At the meeting point ignore the edge to that pin. Any feasible colour different from the pin colour would complete the whole edited board, already ruled out. Use the pin colour there. At an interior pin use the missing colour as a spare. At a side pin the two remaining board neighbours have the same colour, so avoiding it, the old pin colour and the frame colour forbids at most three colours. [ShortRelease.room](extra/Strip/ShortRelease.lean) and [BandRelease.release](Strip/BandRelease.lean) justify this step. The quantifiers in [ShortRelease.internal](extra/Strip/ShortRelease.lean) cover all $13\cdot6\cdot2=156$ internal pins.
4. **Count and palette.** Only old flank colours were copied. The old block had $15\cdot12=180$ pins, the new one $13\cdot12=156$. The loss is $180-156=24$ and the length drops by two.

## 5. Exact scope

At odd $m\ge121$ the [insertion inequality](Strip/Plateau.lean) gives $H_3(m+2,18)\ge H_3(m,18)+24$. If the optimum at $m+2$ is no larger than $12(m+2)-10$, use $H_3(m,18)\ge12m-10$. Otherwise contract its maximizing board as above. Both cases give the reverse inequality. This proves [FinalAnchor.stable](extra/Strip/FinalAnchor.lean) without any numerical test. A constant error can still be positive. No optimality of 121 is asserted.

The eight-row end argument alone gives stability from 127. Between 77 and 127 a positive error propagates upwards to 127. Above 127 it propagates downwards to 127. This proves the [all-height equivalences](extra/Strip/ShortConclusion.lean) for the original 38 heights and the shorter 28 heights. The [count table](ANCHOR_TESTS18.md) uses the stronger ten-row result to reduce these to 24 heights. Neither equality of two tests nor a terminating Boolean procedure establishes that a test returns true. The two-colour upper bound is a separate obligation.

## 6. 中文复核说明

十七行净段保留首尾，内部十五行减成十三行。每组三列的中列都有两种可用颜色，按上下标号排列，前一行的下标号等于后一行的上标号。设首末外接色为 $x,y$。必然被排除的是 $(u_0,d_n)$，仅当所有无序色对相同才额外排除 $(d_0,u_n)$。所以删行须保留端点、相位以及哪些组曾经改变无序色对。

每个内组有十二种连续删法，另加第 3 节的重排。四个内组一起选，左右外组复制相邻内组的选择。先选一套取行方案，再对所有外接色证明等价。这一量词顺序确保同一张新棋盘能处理各个不同的释放。只允许连续删除存在抽象反例，Lean 同时核验了反例与可行重排。

中段外的释放由完整行关系转移。中段内的释放先空出一条中心路径，沿用其余五条路径及两端真实颜色，再向释放格相邻的中心合拢。若该中心能取异于指定色的合法颜色，便得到未释放时的整板补全，矛盾。此时用原指定色填中心。内部指定取未用色，侧框指定避开原色、框色及上下邻格的共同颜色。四种颜色至多禁掉三种。于是 156 枚内部指定都有释放见证。结合端部估计，得到从奇高 121 起的无条件等差递推，仍须另证常数余项为零。

## 7. Reproduction · 重放

Use Lean 4.22.0 with bundled CaDiCaL. Run these separately from the repository root.


```sh
python3 -B formal/check.py --lean /path/to/lean
python3 -B formal/extra/check_word.py --lean /path/to/lean
python3 -B formal/extra/check_full.py --lean /path/to/lean
```

The first command checks the ordinary target. The second isolates the word lemma. The third rebuilds the needed dependencies in an empty directory and audits the contraction and ten-row results. The latter two runs are local supplements and need substantial memory. The temporary compiled word proof alone can exceed 1 GiB. For a frozen JSON report append `--output` and an unused filename to a command.
