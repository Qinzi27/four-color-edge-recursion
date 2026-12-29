# Width 18 on odd heights · 十八列三色超额的稳定性

## Proved statements and open evaluations

Let $H_j(m,18)$ be the maximum number of prescribed cells in an inclusion-minimal nonextendible partial colouring. The frame has one fixed colour. Every prescribed cell is inside the rectangle. At most $j$ colours occur among them, and all four colours are available for extension. A release erases a single prescription, even when that cell touches several vertices of the critical tree.

For odd $m\ge23$ put $E(m)=H_3(m,18)+10-12m$. The following statements about the original grid are proved without an external table or geometric hypothesis.

| Statement | Lean declaration |
|---|---|
| $0\le E(m)\le6$ | [Plateau.range](Strip/Plateau.lean) |
| $E(m+2)\ge E(m)$ for odd $m\ge77$ | [Plateau.step and monotone](Strip/Plateau.lean) |
| If $M=14\cdot5^{18}\cdot2187^{12}\cdot3^{729}+541$, then $E(m)=E(M)$ for odd $m\ge M$ | [Plateau.maximum and constant](Strip/Plateau.lean) |
| Consequently $H_3(m+2,18)=H_3(m,18)+24$ on that tail | [Plateau.tail](Strip/Plateau.lean) |
| The same equality holds at every odd $m\ge127$ | [ShortConclusion.stable](extra/Strip/ShortConclusion.lean), separate [contraction proof](CONTRACTION18.md) |

The strongest version is [FinalAnchor.stable](extra/Strip/FinalAnchor.lean). The [ten-row estimates and a potential modulo three](ANCHOR_TESTS18.md) replace 127 by **121**. This improves the sufficient starting height independently of the numerical values in the list.

This leaves at most six strict rises from height 77 onward. The final value may be any integer in $[0,6]$ as far as these inequalities show. The height $M$ is a sufficient bound with 402 decimal digits. No minimality of this cutoff is claimed.

For a finite set $S$, let $Q(S)$ express that $E(m)=0$ at every $m\in S$. The table distinguishes three sets. Both lists of length 28 contain the 27 odd heights from 23 through 75.

| Set | Lean expression | Exact scope of the equivalence |
|---|---|---|
| Odd 23 through 95, plus 127 | $Q_{38}$, `AnchorCheck.tests 37 = true` | All odd heights from 23 with the contraction proof |
| Odd 23 through 75, plus 127 | $Q_{28}$, `AnchorCheck.tests 27 = true` | All odd heights from 23 with the contraction proof |
| Odd 23 through 75, plus $M$ | $Q_M$, `Plateau.lateTest = true` | Every odd height from 23 onward |

[Plateau.through127, local_iff, global_iff and original](Strip/Plateau.lean) give these equivalences and $Q_M\iff Q_{38}\land E(M)=0$. The ordinary target proves the first two equivalences through height 127. The [supplement](extra/Strip/ShortConclusion.lean) proves `Plateau.Smaller`, so `Plateau.contract` extends both equivalences to every odd height from 23. [LastFailure.iff38](Strip/LastFailure.lean) then reduces 228 pairs to 89. [FinalAnchor.iff38](extra/Strip/FinalAnchor.lean) reduces the same list to 24 heights and 70 pairs, ending at 121. The [corner argument](CORNER18.md) further reduces 70 to 43 pairs. Evaluating the remaining tests is open in Lean.

## 1. From a board to a clean band

Write $p$ for the number of pins. With the critical tree $T$ of [Incidence](Strip/Incidence.lean), a tree vertex pays one unit on the rim, zero otherwise. A non-tree site with $d>0$ neighbours in $T$ pays $d-1$. With no such neighbour it pays two. [RowLedger.identity](Strip/RowLedger.lean) gives

$$
3p+C=36m+2
$$

where $C$ is the sum of row charges. Thus $p\ge12m-9$ implies $C\le36m+2-3(12m-9)=29$.

[CornerCost](Strip/CornerCost.lean) proves a lower bound of three on an open eight-by-eight corner using local Boolean constraints. The near axes are padded. The last row and column are open cuts. The proof counts units, including a possible second unit at the same site. [CornerGrid](Strip/CornerGrid.lean) reads the masks and both charge flags from the actual grid in all four orientations. [CornerSum](Strip/CornerSum.lean) separates columns 9 and 10, then adds the two ends. For $m\ge16$ and $p>4$ this gives $C\ge12$, hence $3p\le36m-10$, and integrality gives $p\le12m-4$. For $p\le4$ the conclusion is immediate. This argument is independent of the pin palette.

The case of equality at one end matters. If its eight rows cost six, each corner costs exactly three and the two central columns cost zero there. A horizontal tree edge in the second row would force a right angle somewhere in that row by connectedness, since $p>72$ rules out a tree confined to one row. The opposite pin has positive charge. [CornerSharp](Strip/CornerSharp.lean) excludes its configuration even when a horizontal neighbour lies beyond the open side. [CornerEnd](Strip/CornerEnd.lean) also excludes the two central columns, then uses the absence of a horizontal edge to force six units on the boundary row alone.

Remove only that row at a tight end, and eight rows at an end of cost at least seven. If $r$ ends use eight rows, the deleted length is $2+7r$ and the remaining bill is $B\le29-12-r=17-r$. [EndBudget.trim](Strip/EndBudget.lean) proves this with the exact sum of the remaining rows. The remaining interval has an untouched neighbouring row on each side.

A row of zero charge is clean. The following consecutive charge sequences and their reversals cannot occur in the remaining interval.

```
0001000    000020000   0000110000
000010100  00010010    0001011000
0001001100 0010101000  000100200
```

[UnitRow](Strip/UnitRow.lean) handles the first word analytically. [FeeWords](Strip/FeeWords.lean) and [FeeGrid](Strip/FeeGrid.lean) treat the other eight and both orientations. The local SAT calls return hints. [PropTrace](Strip/PropTrace.lean) constructs proof terms from those hints, so an unchecked solver verdict cannot discharge a goal.

[WordBound](Strip/WordBound.lean) reads charges from right to left. A state records a real prefix of the already read suffix and a credit $p_0'$. A legal transition on charge $c$ must retain a prefix with credit $p_1'$ satisfying $s+p_1'\le p_0'+tc$. The kernel checks all entries for $c=0,1,2$. For $c\ge3$ one may reset because $2+14\le3\cdot7$ and $3+48\le3\cdot19$. Summing over the interval of length $n$ and dropping the final nonnegative credit gives

$$
2n\le7B+14\quad\text{if eight consecutive clean rows are absent},\qquad
3n\le19B+48\quad\text{if seventeen are absent}.
$$

| $r$ | $B$ at most | Removed | $m$ at most without eight | $m$ at most without seventeen |
|---:|---:|---:|---:|---:|
| 0 | 17 | 2 | $2+\lfloor133/2\rfloor=68$ | $2+\lfloor371/3\rfloor=125$ |
| 1 | 16 | 9 | $9+126/2=72$ | $9+\lfloor352/3\rfloor=126$ |
| 2 | 15 | 16 | $16+\lfloor119/2\rfloor=75$ | $16+333/3=127$ |

Consequently the intervals in [CleanBand](Strip/CleanBand.lean) exist for $m>75$ and $m>127$, respectively. This conclusion needs no parity restriction.

## 2. Why inserting two rows preserves minimality

[StandardRun](Strip/StandardRun.lean) proves that the internal rows of a clean interval of length at least six have tree positions $2,5,8,11,14,17$ in one-based coordinates. [ColourRun](Strip/ColourRun.lean) reads the prescribed flank letters of the six triples. The centres on the terminal rows need not have a prescribed colour.

Take an eight-row interval. [Turn.position](Strip/Turn.lean) finds one of its six internal rows $p$ such that exchanging left and right pins in every triple simultaneously yields a proper row $q$. The boundary triples satisfy the frame conditions. [TurnEdit.locate](Strip/TurnEdit.lean) verifies the neighbouring rows, including when one is terminal.

1. Replace $p$ by $p,q,p$. Each centre has two distinct prescribed flank colours. Its two available colours are unchanged by the swap. A sequence of three centres in a column must alternate, so the first and third colours coincide. Every old filling extends across the new triple and every new filling contracts back. The exact walk relation holds for arbitrary entering and exiting full rows.
2. The same relation applies when a pin outside the block is released, including in the adjacent row. No assumption fixes the neighbouring terminal colours. The relation without releases rules out a completion of the edited word.
3. For each of the 36 pins in the block, first omit its column of three centres. A release of an old flank followed by restoration of its prescribed colour gives a filling off the old centre. [BandInsert.grow](Strip/BandInsert.lean) extends it off the three-centre column. Colour the path inwards from both ends. Each greedy step has at most three coloured neighbours. At the final centre ignore the edge to the selected pin. Any admissible colour other than the pin colour would complete the board. Use the pin colour there and recolour the released pin. [BandRelease.release](Strip/BandRelease.lean) and [BandInsert.room](Strip/BandInsert.lean) check the spare colour, including the side frame.
4. The palette is unchanged. Each new row contributes twelve pins, giving $2\cdot12=24$. [TurnEdit.grow](Strip/TurnEdit.lean) produces a real minimal board of height $m+2$ when $m>75$ and $p>12m-10$.

If the optimum equals the lower bound at odd $m\ge77$, the lower bound at $m+2$ already gives an increase of at least 24. Otherwise use the construction on an optimum. Subtract $12(m+2)=12m+24$ to obtain monotonicity of $E$.

## 3. Why the late test suffices

Put $N=5^{18}2187^{12}3^{729}$. [Peak.codeCount](Strip/Peak.lean) bounds the number of marked dense cuts by $N$. The marks carry the two full-row languages and data for releases at the seam. [DenseCut.splitAfter](Strip/DenseCut.lean) generalizes the protected prefix length and the modulus.

Among odd heights at least 77, a maximum of $E$ exists since its values lie in $\{0,\ldots,6\}$. Choose the first height $m$ attaining it. Suppose $m>14N+541$. Oddness gives $m\ge14N+543$. Thus

$$
H_3(m,18)-11m\ge m-10\ge14N+533>7(2N+76).
$$

After protecting 76 rows there must be at least $2N+1$ rows with at least twelve pins. Otherwise only $76+2N$ rows could contribute positively above eleven, by at most $18-11=7$ each. The pigeonhole principle gives two equal marks of the same parity. Exchanging their continuations gives minimal boards at odd heights $a,b\ge77$ with $a<m$, $a+b=2m$ and combined pin count $2H_3(m,18)$. Consequently

$$
\begin{aligned}
E(a)+E(b)&=H_3(a,18)+H_3(b,18)+20-12(a+b)\\
&\ge 2H_3(m,18)+20-24m=2E(m).
\end{aligned}
$$

Neither term exceeds the maximum. Both must attain it, contradicting $a<m$. Hence the first maximum occurs by $M=14N+541$. Monotonicity now makes the entire odd tail constant.

If $E(127)=0$, monotonicity and nonnegativity imply $E(m)=0$ at every odd height between 77 and 127. This removes the ten tests $77,79,\ldots,95$ from the original list. Applying the same argument with $M$ instead of 127 proves the all-height equivalence. For the smaller endpoint 127 it would suffice to map each violating board of odd height $127<m\le M$ to any violating board of smaller odd height at least 23. A 17-row interval is available at every such input. [ShortConclusion.shrink](extra/Strip/ShortConclusion.lean) constructs that map with height exactly $m-2$ and exactly 24 fewer prescriptions. Its proof does not use $M$.

## 4. What the checks mean

[BoardCheck](Strip/BoardCheck.lean) enumerates partial rows by the five cell symbols and full rows by four colours. The initial and terminal frame tests are explicit. The equivalences for possible completions, the original palette, each single release and every bounded interval of pin counts refer to [Grid](Strip/Grid.lean). [AnchorCheck](Strip/AnchorCheck.lean) uses the inclusive interval $[12m-9,12m-4]$. Its lower endpoint is the smallest integer exceeding $12m-10$. The upper endpoint follows from the four corners. Exponential enumeration is a reference implementation. A faster certified proof may use either direction of the equivalence.

The two-colour tests in [AnchorMove.Second](Strip/AnchorMove.lean) cover only odd heights $25\le m<\mathrm{Peak.limit}(2)$ with $3\nmid m$. At multiples of three the known upper bound already agrees with the construction. At other heights the first forbidden pin count is $34\lfloor m/3\rfloor+3+2\,\mathbf{1}_{m\bmod 3=2}$ and the unconditional upper endpoint is $\lfloor(34m+6)/3\rfloor$. Empty intervals at these heights together with $Q_M$ (or $Q_{28}$ using the supplement) are equivalent to both proposed optimum formulas. They imply the period statement below. This is a sufficient route to that statement, since errors in the separate maxima might cancel.

$$
\forall B\ge3\text{ odd},\ \forall t>0\text{ even},\quad
\operatorname{PeriodFrom}(3(H_3-H_2)-2m,B,t)\iff B\ge25\ \land\ 6\mid t.
$$

No numerical pass for either large test is asserted. For small controls run

```sh
python3 -B formal/witness/board_check.py --lean /path/to/lean
```

The independent projection check enumerates every rectangular shape of positive area at most four. For each complete legal colouring it erases every subset of cells, obtaining all extendible partial boards. For 2,180 boards across eight shapes, all five budgets and 155 exact-count queries it compares the results to the executable definitions. This is an implementation check, separate from the kernel theorems.

## 5. 中文结论与核验范围

令 $E(m)=H_3(m,18)+10-12m$。奇高 $m\ge23$ 时，四角共付至少 12 份，代入 $3p+C=36m+2$，由 $3p\le36m-10$ 和整数性得到 $p\le12m-4$。合并已有下界即 $0\le E(m)\le6$。

若 $E(m)>0$，总费用至多 29。紧端仅扣一行，否则扣八行。设扣八行的端数为 $r$，则中段预算至多 $17-r$，长度为 $m-2-7r$。九种禁词及其反序给出的两张势表排除了高度超过 75 却没有八连净行、高度超过 127 却没有十七连净行的情况。

八行净段给出六条可选内行，其中至少一行允许六组同时互换左右指定。将这一行换成“原行、交换行、原行”，逐项证明调色板、不可延拓性和每个指定的释放。新板增加两行和 24 枚指定。若原板已取下界，则下一奇高的下界给出同样的不等式。因此 $E$ 从奇高 77 起单调不减，最多严格上升六次。上文第 3 节的切面交换进一步证明 $E$ 在奇高 $M$ 以后恒定。

原 38 项与缩减后的 28 项在 Lean 中已证等价，覆盖 23 至 127 的连续奇高。主工程可将末项 127 换成 $M$ 来覆盖全部奇高。[删行补证](CONTRACTION18.md)则在实际极小棋盘上完成了反向操作，先证明从奇高 127 起超额恒定。通过[十行端部和模 3 势](ANCHOR_TESTS18.md)，又把充分起点降至 121，先得到 $23,25,\ldots,67,121$ 这 24 个高度的 70 组取值，再用[角部证明](CORNER18.md)将其缩至 43 组。故原来的 38 项及缩短的 28 项各自都等价于全部奇高 $m\ge23$ 的三色公式。两者均不再需要 `Geometry`。清单本身仍须逐项证实。二色余下两类高度也需独立上界。目前尚不能把最小正偶周期 6、最早奇起点 25 写成无条件的 Lean 结论。
