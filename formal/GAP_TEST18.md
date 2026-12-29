# A finite criterion for the gap alone at width 18

**Lean 4.22.0 · 29 December 2026**

[Statement](Strip/GapTest.lean) · [Residues](Strip/Residues.lean) · [Neutral loops](Strip/Neutral.lean) · [Early return](Strip/ShortReturn.lean) · [Preservation](Strip/Anchors.lean)

Let $H_j(m)$ denote the optimum on the original width-18 framed board for a budget of $j$ prescribed colours. Write $R(m)=3(H_3(m)-H_2(m))-2m$ on odd heights. Periods count rows.

**Status.** The new results give an unconditional period, a bound on the transient, and a finite test equivalent to the proposed classification of every valid start and period. The test has **not** been evaluated in Lean. No new grid optimum or sharp onset is assumed. The much smaller bounds in [FiniteTail](FINITE18.md) concern a different question, namely the two individual optimum formulas. Here equal errors in the two maxima are allowed to cancel.

## 1. Reusable cuts

Use [the marked row](Strip/Exchange.lean) at the end of a nonempty prefix. Its data comprise the prescriptions, the two disjoint sets of compatible full rows, and one full-row witness for each release on that row. The witnesses are needed even when the two ordinary sets match, as shown by [this counterexample](witness/SeamFailure.lean). A row with at least 12 pins is dense. The established bound on the number of dense marks is
$$
M=5^{18} 3^{84} 3^{729}=5^{18}3^{813}.
$$

Suppose the same mark occurs at cuts $i,k$ in one board. Attach the suffix after $k$ to the prefix ending at $i$. The hybrid is again minimal. The mark at $i$ survives with its own witnesses, using the left halves from $i$ and the right halves from $k$. At a cut strictly before $i$ the whole backward language is unchanged. Indeed a continuation from that cut must pass through the unchanged letter at $i$. After that letter it already fits its pins and horizontal conditions, so equality of the two restricted backward sets suffices. This also preserves releases made on earlier rows. The palette budget holds since every row in the hybrid belongs to the original word. See [Anchors.preserve](Strip/Anchors.lean).

## 2. Exact integer scores from bounded tags

For a word $w$ of length $m$ with $p$ pins set
$$
F_2(w)=3p-34m,\qquad F_3(w)=p-12m.
$$
Both are additive. Call a board good if it is minimal, odd in height and has $F_j\ge-56$. Every optimum at odd height at least 25 is good, and every minimal board there satisfies $F_j\le6$ by [Peak.bounded](Strip/Peak.lean) and optimality. For the same mark at two cuts $i,k\ge25$ of the same parity, the two hybrids have odd heights at least 25. Their respective scores are
$$
F_j(w)+D,\quad F_j(w)-D,\qquad D=F_j(w_{\le i})-F_j(w_{\le k}).
$$
Both are at most 6. As $F_j(w)\ge-56$, we have $|D|\le62$. If the prefix scores agree modulo 63 then $D=0$. Store the mark, the cut parity and this residue. There are at most $K=126M$ tags, and equality of tags now gives equality of integer prefix scores.

## 3. Finding a short loop despite sparse rows

For any prefix length $s\ge25$ a good board can gain at most $20K$ in its remaining suffix. To see this, let $x$ be the prefix score. If the final score exceeds $x+20K$, for each $b=0,\ldots,K$ take the last prefix at or below $x+20b$ after or at $s$. The next row raises the score. For two colours the increment at $c$ pins is $3c-34$, and for three it is $c-12$. It never exceeds 20 and is negative for $c\le11$. Each selected endpoint is therefore dense, with score in $(x+20b,x+20b+20]$. These intervals are disjoint, so the $K+1$ tags are distinct. This contradicts the count. The last-crossing argument works even for nonmonotone prefixes.

Put $S=21(K+25)+20K+57=41K+582$. The prefix of length $S$ has score at least $-56-20K$. If it had at most $K$ dense endpoints after row 25 then
$$
p\le 11S+7(K+25).
$$
This gives $3p-34S\le -S+21(K+25)=-20K-57$ and $p-12S\le -S+7(K+25)\le-20K-57$. Both contradict the lower bound. Two of the dense endpoints have the same tag, giving a positive even length $d\le S$ and a segment of score zero. This is [Neutral.first](Strip/Neutral.lean).

## 4. The second deletion and the length bound

Protect the first $S$ rows. Define
$$
B(d)=21(dK+S)+57,\qquad B=B(S)=21S(K+1)+57.
$$
If the board has length $m\ge B(d)$ then more than $dK$ dense endpoints occur after $S$. Otherwise $p\le11m+7(dK+S)$ would imply $F_j\le-57$. Two later cuts therefore match both in tag and modulo $d$. Deleting the interval preserves the score, parity and length modulo $d$. It also preserves the protected loop by Section 1. Repeating strictly decreases the length, producing a board shorter than $B(d)$.

Conversely, duplicating the protected loop leaves both original endpoints marked. Iterating adds any nonnegative multiple of $d$ at zero score cost. Every target $m\ge B(d)$ congruent to the shortened length is reachable. This argument keeps all repetitions in one actual board. It never assumes that cycles extracted from different boards can be joined.

## 5. Evaluating the difference

For odd $m<B$ use the two grid optima. At $m\ge B$, for each budget consider all good boards of length $h<B(d)$ with a protected loop of length $d\le S$ and $h\equiv m\pmod d$. Take the largest $F_j+56$ in each collection. Each candidate gives a board at $m$, and an optimum at $m$ supplies a candidate by Sections 3 and 4. Thus these are the two true shifted optima $a$ for two colours and $b$ for three colours. Cancelling the offsets gives
$$
3b-a-112=3(H_3-12m+56)-(3H_2-34m+56)-112=R(m).
$$

Only the remainders modulo $d$ matter above $B$. Consequently $P=\operatorname{lcm}(1,\ldots,S)$ is a period from $B$ by [Residues.periodic](Strip/Residues.lean). The quantities $S,B$ have 405 and 809 decimal digits respectively. Neither count describes the much larger $P$. This is a finiteness proof, far beyond the range of direct enumeration.

[GapTest.iff_periods](Strip/GapTest.lean) proves the equivalence of the following statements.

1. $R(23)\ne R(29)$ and $R(m+6)=R(m)$ for all odd $25\le m<B+P$, with the values computed by the finite description above.
2. For each odd $b_0\ge3$ and positive even $t$, the shift $t$ works from $b_0$ exactly when $b_0\ge25$ and $6\mid t$.

For $m\ge B$ fold $m$ to $B+((m-B)\bmod P)$. Both the original and the shifted arguments keep their residues, including at the wrap. The test therefore gives the global six-row step. Every positive even period is divisible by six because $3\mid 2t$. The step failure at 23 excludes all earlier odd starts even for larger shifts, by comparing $23,29,23+t,29+t$. Conversely the classification gives the step from 25 and rules out the step from 23. The test is a finite mathematical predicate, with the mark sets and witness choices ranging over finite row domains. It is not an executable evaluation of those choices.

## Background and scope

Arithmetic progressions and quadratic size bounds have substantial prior literature. See [To on unary automata](https://arxiv.org/abs/0812.1291) and [Almagor et al. on one-letter tropical weighted automata, Section 3](https://doi.org/10.4230/LIPIcs.CONCUR.2026.10). Changing the sign of the weights exchanges min and max. The count here concerns marks at dense rows on high-scoring framed boards. It does not count all states of a unary automaton. The specific work above is to preserve single-pin releases at earlier cuts, bound recovery from sparse prefixes and obtain an explicit grid-level equivalence. No claim of priority is made.
