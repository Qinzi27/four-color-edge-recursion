# Width 18 · A finite test on actual boards

**Lean 4.22.0 · 2026-12-29**

[Exact row relation](Strip/LocalPath.lean) · [Exchange lemma](Strip/Exchange.lean) · [Peak theorem](Strip/Peak.lean) · [Equivalences and period](Strip/FiniteTail.lean)

For odd heights let $H_j(m)$ be the largest number of prescribed cells in an inclusion-minimal conflict of width 18 using at most $j$ prescribed colours. The completion uses four colours. The monochromatic frame is fixed and never released. Write $D_2=3H_2-34m$ and $D_3=H_3-12m$. Set

$$
M=5^{18}3^{813},\qquad L_2=126M+582,\qquad L_3=42M+186.
$$

[Peak.peak](Strip/Peak.lean) proves **unconditionally** that in each odd residue class modulo six, $D_2$ attains its maximum on the tail starting at 25 before $L_2$. The same holds for $D_3$ from 23 before $L_3$. The bounds are strict. Each cutoff has 403 decimal digits. They limit counterexamples in principle and are far too large for direct enumeration.

[FiniteTail.finite_iff](Strip/FiniteTail.lean) proves an equivalence between the following tests on the original maxima and the two full formulas below.

| Odd heights tested | Additional restriction | Required upper bound |
|---|---|---|
| $25\le m<L_2$ | $m\equiv1\pmod 6$ | $D_2(m)\le-28$ |
| $25\le m<L_2$ | $m\equiv5\pmod 6$ | $D_2(m)\le-56$ |
| $23\le m<L_3$ | None | $D_3(m)\le-10$ |

The two formulas are $H_2(m)=34\lfloor m/3\rfloor+2+2[m\equiv2\pmod3]$ from 25 and $H_3(m)=12m-10$ from 23. Both are restricted to odd heights. The multiples of three already have a [separate exact proof](Strip/Eighteen.lean).

**Status.** The equivalence is proved. The finite tests have not been evaluated in Lean. A second equivalent condition is existence of the two local tables described below. No instance of those tables is supplied. The proof of period 6 and onset 25 in [FiniteTail.periods](Strip/FiniteTail.lean) still has the premise `Tests`. That premise is sufficient for the period claim. Necessity here concerns the pair of optimum formulas. Equal shifts in the two optima could cancel in their difference.

## Why a single marked row works

For a cut after row $i$, write $A$ for all last rows of legal prefix fillings. Write $B$ for all rows from which the unmodified suffix can reach the bottom frame. The original board is impossible precisely when $A\cap B$ is empty. At a dense cut with prescribed row $p$ keep all of $A$ and restrict $B$ to rows satisfying the pins in $p$, left frame and horizontal inequalities. This restriction may include rows that fail the right frame. They do no harm because $A$ checks both sides.

A pin released strictly above the cut still leaves the pins of $p$ intact. Its prefix witness ends in a row recognized by the restricted $B$. A release strictly below the cut needs the unmodified $A$. A release **on** the cut may violate $p$. For each prescribed column store a full row of one completion after that particular release. Other columns use a fixed dummy row. Two identical marked cuts in the same word can now exchange suffixes in both directions. Prefix and suffix halves of each witness can be joined at their common row. The ordinary sets remain disjoint and the new pin palette is contained in the old one. [Exchange.hybrid](Strip/Exchange.lean) proves all cases, including the palette check.

## Counting marked cuts

1. Each column of $p$ has five symbols. With $k\ge12$ pins, filling from left to right leaves at most $3^{18-k}\le3^6=729$ choices because a free cell must differ from its predecessor. A pin has at most one choice. [StateSize.rows](Strip/StateSize.lean) uses a covering list that may overcount.
2. A candidate lies in the left set, the right set or neither. Disjointness rules out the fourth case. The pair needs at most $3^{729}$ codes by [CodeBook.pairs](Strip/CodeBook.lean).
3. Releasing one of $k$ pins leaves $19-k$ free cells. The $k$ separate witness rows have at most $3^{k(19-k)}$ choices. Since $84-k(19-k)=(k-12)(k-7)\ge0$, this is at most $3^{84}=2187^{12}$. [SmallKey.keys](Strip/SmallKey.lean) counts only active columns.
4. Multiplication gives $5^{18}3^{84}3^{729}=M$. [DenseCut.extend](Strip/DenseCut.lean) sums conditional covers, so the row candidates may depend on $p$. The six possible height residues multiply the count by six.

## Why the bounds include the last odd height

With at most $6M$ dense rows after row 25, at most $6M+25$ rows exceed 11 pins. Each adds at most $18-11=7$. Hence $p\le11m+7(6M+25)$. The certified lower bounds give $3H_2\ge34m-56$ and $H_3\ge12m-10$. For a maximizing board the density inequality would imply respectively

$$
34m-56\le33m+21(6M+25)\quad\Rightarrow\quad m\le126M+581,
$$

$$
12m-10\le11m+7(6M+25)\quad\Rightarrow\quad m\le42M+185.
$$

Thus at or above $L_j$ there are at least $6M+1$ dense endpoints after row 25. [DenseIndex.dense](Strip/DenseIndex.lean) selects them in strictly increasing order. Two have identical codes and residues. Their distance $d>0$ is divisible by six. The exchanged boards have lengths $m-d$ and $m+d$, and the shorter retains at least 26 rows. Their pin counts sum to twice the original count, since each prefix and suffix is used once in each direction. Re-optimizing each length can only increase the total. Consequently

$$
D_j(m-d)+D_j(m+d)\ge 2D_j(m).
$$

The integer scores have upper bounds 6 and $-1$. Both become nonnegative after adding 56 on the stated tails. In a fixed residue class take the first height attaining its maximum score. If that height were at least $L_j$, neither exchanged score could exceed the maximum and their sum inequality would force both to attain it. The shorter height contradicts the choice of first occurrence. This proves [Peak.peak](Strip/Peak.lean). It does not require every edited word to have optimal weight.

## A second test using local inequalities

[LocalPath.exact_iff](Strip/LocalPath.lean) keeps the **unrestricted** forward and backward row languages. For each letter, the next forward set equals the image of the previous one and the previous backward set equals the inverse image of the next one. The initial forward set is the top frame. The final backward set is the bottom test. The sets are disjoint at each cut. Every single-pin release of the letter must allow an edge from the forward set before it to the backward set after it. A common palette covers all letters. Induction proves both directions of the equivalence with the original minimality definition at any width.

[PathCap.Table](Strip/PathCap.lean) records an integer bound or an absent entry for each phase, pair and palette. The phase is $h$ until 28 and $28+((h-28)\bmod6)$ thereafter. Here $h$ counts all consumed rows, including the final one. Every selected terminal state must be live, and liveness propagates backwards. A live start needs a nonnegative entry. A step to a live state must carry the previous bound plus its normalized weight to a finite upper bound at the destination. The closing inequalities are those of the table above, plus the known two-colour bound 6 on residue 3.

[PathComplete.criterion](Strip/PathComplete.lean) proves the converse. A cut is live when some suffix reaches a selected terminal. Fix such a suffix. Every prefix with that cut, phase and palette can precede it. The terminal cap minus that suffix score bounds every reachable prefix score. A nonempty set of integers bounded above attains its maximum. Use this maximum for the entry and leave unreachable states absent. [FiniteTail.tables_iff](Strip/FiniteTail.lean) relates both certificate problems to the finite tests. The domains of the local checks are finite. Their integer potentials are existential and the proof does not enumerate all assignments.

## 中文核对要点

本次无条件证明了两个余项在每个奇数同余类上的最大值，都可以在显式有限区间内取得。界限包含二色最后一个奇高度 $126M+581$ 和三色最后一个奇高度 $42M+185$。原始上界、精确公式与两张局部势表的存在性三者等价。这个结论只要求检查原始棋盘，免去了单独假定外部扫描覆盖所有极小障碍的步骤。现有 C++ 表使用不同的状态，尚未转译为这两张表。

关键在于释放指定时分三种位置。切面上方的释放仍保留整行指定，下方的释放可以使用完整前缀语言。恰在切面上的释放需要额外保存一行补全见证。两个切面交换后，指定色不会增加。较短和较长棋盘的行数之和、指定数之和均保持为原来的两倍。取同余类中**首次达到最大余项**的高度，较长者已经无法提高最大值，故较短者也必须取等。这一步给出有限上界，并不假设所有较短棋盘都最优。

若有限检验通过，令 $m=6a+r$。按 $r=1,3,5$ 的顺序，两色极值分别为 $68a+2,68a+36,68a+38$，三色极值为 $72a+2,72a+26,72a+50$。逐项相减得到 $4a,4a-10,4a+12$，故 $3(H_3-H_2)-2m$ 依次为 $-2,-36,26$。任意正偶周期 $t$ 要求 $3\mid2t$，所以 $6\mid t$。在 23 行，三色公式与已核验二色见证给出 $3(266-244)-46=20$ 的上界，而 29 行余项为 26。任何正六倍数从 23 行出发都进入余项 26 的尾部，故最早奇起点为 25。精确起点的这个推论仍以有限检验为条件。

## A negative control for removing the release witnesses

[SeamFailure.lean](witness/SeamFailure.lean) uses Lean colours $0,1,2,3$, with frame colour 1. Each dot is blank. In row order the width-three board is
$$(3{.}2,\ {..}3,\ 0{..},\ 2{.}0,\ 0{.}2,\ {..}0,\ 3{.}2,\ {.}0{.},\ {...}).$$

Use cuts after rows 1 and 7. The common pinned row is $3{.}2$, the forward set is the singleton $\{302\}$ and the **restricted** backward set is $\{312\}$. The nine-row word is minimal. Duplicating rows 2 through 7 gives fifteen rows. In this longer board, even after releasing the right pin of row 7 its neighbours above, below and on the frame already carry $0,3,1$. Hence the released cell must still be 2. This release cannot restore a completion. The weakened test would therefore allow a duplication that loses minimality.

This counterexample concerns the restricted pair in the dense coding argument. It does not contradict [LocalPath](Strip/LocalPath.lean), whose backward language includes arbitrary predecessor rows. It also does not show that the current witness count is optimal. The separate check runs with the positive and negative controls in [negative.py](witness/negative.py).

## Background

Minimal forbidden patterns under restriction occur in [Briceño, Definition 4.2](https://arxiv.org/pdf/1411.2289). Reading prefixes and suffixes with two automata is classical, see [Gerdjikov, Mihov and Schulz, Definition 8](https://arxiv.org/pdf/1803.04312). Eventual arithmetic progressions for max-plus rational series are also classical, see [Blondel, Gaubert and Portier, Theorem 3](https://arxiv.org/pdf/1010.3685). Here the specific claims to check are the release condition, the count for dense cuts and its application to these two framed-grid optima. No priority claim is made.
