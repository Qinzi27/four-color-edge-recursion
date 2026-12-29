# What the upper tests still require · 十八列三色上界逐项清单

**Lists before applying the corner bound.** Each interval contains the inclusive pin counts in that version of the test. [The stronger proof](CORNER18.md) cuts every upper endpoint to at most $12m-8$. The last column then has 43 remaining pairs. The table keeps the earlier endpoints for comparison with the original certificates. A dash means that the corresponding list does not request a test. Each list is a necessary and sufficient condition for the same three-colour formula on all odd heights $m\ge23$. Generating this table alone proves no upper test.

## 1. The last possible failure

A violating board has $p=12m-10+e$ for an integer $e\ge1$. The corner bound gives $e\le6$. By [RowLedger.identity](Strip/RowLedger.lean) the charge is

$$
C=36m+2-3(12m-10+e)=32-3e\in\{29,26,23,20,17,14\}.
$$

The [original list](Strip/AnchorCheck.lean) consists of $37+1=38$ heights, each with six possible counts. [Plateau.local_iff](Strip/Plateau.lean) removes the ten heights from 77 through 95, since an excess there propagates to 127. [ShortConclusion.original](extra/Strip/ShortConclusion.lean) proves the all-height equivalence, using [contraction](CONTRACTION18.md) above 127.

Suppose the final test passes but some earlier odd height fails. Choose the **last** failure below the final height. Increasing it by two must give a passing height. If a violating board at that last failure has eight consecutive internal rows of zero charge, [TurnEdit.locate and insert](Strip/TurnEdit.lean) add two rows and 24 pins. This preserves $e>0$, a contradiction. The argument applies even below height 75.

Trim $a,b$ rows with charges $p_a,p_b$ at the ends. Put $n=m-a-b$ and $B=C-p_a-p_b$. Without eight clean rows, [WordBound.lengthBound](Strip/WordBound.lean) gives $2n\le7B+14$. Substitution yields

$$
2m+21e \le 7\cdot32+14-(7p_a-2a)-(7p_b-2b).
$$

The first end rule takes one row costing at least six, or eight costing at least seven. The penalties are at least $42-2=40$ and $49-16=33$. Hence $2m+21e\le238-66=172$. The early tests now need only $1\le e\le\lfloor(172-2m)/21\rfloor$. The [last-failure proof](Strip/LastFailure.lean) gives 83 early pairs plus six pairs at 127. It proceeds downwards in steps of two. It never assumes that an arbitrary violating board is the last one.

## 2. Improving both endpoints

At either end use the first applicable case below. Rows are counted inwards from that end.

| Sufficient charge | Trim | Lower bound on $7p_a-2a$ | Lower bound on $19p_a-3a$ |
|---|---:|---:|---:|
| At least 8 on the first eight rows | 8 | $56-16=40$ | $152-24=128$ |
| At least 9 on the first ten rows | 10 | $63-20=43$ | $171-30=141$ |
| All remaining cases give at least 6 on the first row | 1 | $42-2=40$ | $114-3=111$ |

In the last case the first eight rows cost six or seven and the first ten at most eight. For cost six, [CornerEnd.boundary](Strip/CornerEnd.lean) applies. For seven, each nine-column half pays at least three by its corner. Their costs are three and four in some order. Rows nine and ten together cost at most one. [EndTen.sharp](extra/Strip/EndTen.lean) checks the constraint on the two halves, with a top frame, side guards, four-cycle exclusion and the consequence of connectedness that a horizontal edge in row two forces a turn there. [EndTenGrid.first](extra/Strip/EndTenGrid.lean) reads those conditions from the board and yields at least three units per half on row one. [EndTenBudget.trim](extra/Strip/EndTenBudget.lean) proves simultaneous bounds. Each piece uses at most ten rows and $m\ge23$, so they are disjoint.

Without eight clean rows we obtain $2m+21e\le238-2\cdot40=158$. Thus $2m\le137$ and an odd early failure has $m\le67$. Without seventeen, $3n\le19B+48$ instead, so

$$
3m+57e\le19\cdot32+48-2\cdot111=434,\qquad
3m\le434-57=377,\qquad m\le125.
$$

A violation above 125 therefore admits [contraction](CONTRACTION18.md). It suffices to test 125 and proceed backwards. [TwentyFour.step](extra/Strip/TwentyFour.lean) uses $1\le e\le\lfloor(158-2m)/21\rfloor$ for the early tests. For $e=1,2,3,4,5,6$, the numbers of eligible early odd heights are $23,18,13,8,2,0$. The total is $23+18+13+8+2+0+6=70$ on $23+1=24$ heights.

### The last test can move from 125 to 121

[ModSeventeen](extra/Strip/ModSeventeen.lean) improves the no-seventeen bound. Scan the charge word from right to left. Define $G(B)=4B+7\lfloor B/3\rfloor$. If the suffix has cost $B$ and $r=B\bmod3$, prepending cost $c$ increases $G$ by $4c+7\lfloor(r+c)/3\rfloor$. Each of 76 prefixes has a credit for each residue. For a legal step $u\to v$ the table verifies

$$
1+p_v((r+c)\bmod3)\le p_u(r)+4c+7\lfloor(r+c)/3\rfloor.
$$

The empty prefix has credit 16 for every residue. If $c\ge3$, resetting to the empty prefix works because $1+16\le12+7$. Adding the step inequalities cancels successive credits. The final credit is nonnegative, so $n\le16+4B+7\lfloor B/3\rfloor$.

Since $p_a,p_b\ge6$, we have $B+3e=32-p_a-p_b\le20$ and $\lfloor B/3\rfloor+e\le6$. Each endpoint choice satisfies $a+23\le4p_a$ and $b+23\le4p_b$. Hence

$$
\begin{aligned}
m&=n+a+b\\
&\le16+4(B+p_a+p_b)+7\lfloor B/3\rfloor-46\\
&\le16+4(32-3e)+7(6-e)-46=140-19e.
\end{aligned}
$$

Thus $e\ge1$ implies $m\le121$ in the absence of seventeen clean rows. [FinalAnchor](extra/Strip/FinalAnchor.lean) keeps all early tests and uses height 121 in place of 125. This is the last column below. An independent left-to-right calculation verifies the length inequality for budgets 0 through 17. It is strict for $B=1,2,5$, with respective slack 1, 2, 1. The proof does not need the bound to be sharp.

## 3. Inclusive intervals · 指定格数闭区间

| $m$ | $12m-10$ | Original 38 | Narrowed 28 | Narrowed 24 |
|---:|---:|---:|---:|---:|
| 23 | 266 | 267–272 | 267–272 | 267–271 |
| 25 | 290 | 291–296 | 291–295 | 291–295 |
| 27 | 314 | 315–320 | 315–319 | 315–318 |
| 29 | 338 | 339–344 | 339–343 | 339–342 |
| 31 | 362 | 363–368 | 363–367 | 363–366 |
| 33 | 386 | 387–392 | 387–391 | 387–390 |
| 35 | 410 | 411–416 | 411–414 | 411–414 |
| 37 | 434 | 435–440 | 435–438 | 435–438 |
| 39 | 458 | 459–464 | 459–462 | 459–461 |
| 41 | 482 | 483–488 | 483–486 | 483–485 |
| 43 | 506 | 507–512 | 507–510 | 507–509 |
| 45 | 530 | 531–536 | 531–533 | 531–533 |
| 47 | 554 | 555–560 | 555–557 | 555–557 |
| 49 | 578 | 579–584 | 579–581 | 579–580 |
| 51 | 602 | 603–608 | 603–605 | 603–604 |
| 53 | 626 | 627–632 | 627–629 | 627–628 |
| 55 | 650 | 651–656 | 651–652 | 651–652 |
| 57 | 674 | 675–680 | 675–676 | 675–676 |
| 59 | 698 | 699–704 | 699–700 | 699–699 |
| 61 | 722 | 723–728 | 723–724 | 723–723 |
| 63 | 746 | 747–752 | 747–748 | 747–747 |
| 65 | 770 | 771–776 | 771–772 | 771–771 |
| 67 | 794 | 795–800 | 795–795 | 795–795 |
| 69 | 818 | 819–824 | 819–819 | — |
| 71 | 842 | 843–848 | 843–843 | — |
| 73 | 866 | 867–872 | 867–867 | — |
| 75 | 890 | 891–896 | 891–891 | — |
| 77 | 914 | 915–920 | — | — |
| 79 | 938 | 939–944 | — | — |
| 81 | 962 | 963–968 | — | — |
| 83 | 986 | 987–992 | — | — |
| 85 | 1010 | 1011–1016 | — | — |
| 87 | 1034 | 1035–1040 | — | — |
| 89 | 1058 | 1059–1064 | — | — |
| 91 | 1082 | 1083–1088 | — | — |
| 93 | 1106 | 1107–1112 | — | — |
| 95 | 1130 | 1131–1136 | — | — |
| 121 | 1442 | — | — | 1443–1448 |
| 127 | 1514 | 1515–1520 | 1515–1520 | — |

## 4. How to use the list · 核验顺序

The [Boolean procedure](Strip/BoardCheck.lean) exhausts actual partial boards and full-row colourings. [FinalAnchor.compact](extra/Strip/FinalAnchor.lean) equates the conjunction of the last column to the all-height three-colour formula. To establish a row with a faster verifier, apply the reverse direction of BoardCheck.empty_iff and exclude attainment for every count in its closed interval. A solver transcript without a proof of coverage is insufficient. To reproduce the arithmetic run `python3 -B -O formal/witness/anchor_counts.py`. The script enumerates the endpoint cases independently of the quotient formula.

先验证末项 121，再由高向低验证。上表破折号只表示该清单无需直接检验这个高度。若存在最后一个提前超界的奇高，它的下一奇高已经通过上界，因此不可能有可用于增行的八行内部净段。此时用两端各至少 40 的扣减得到 $2m+21e\le158$。例如 $m=67$ 时，$21e\le158-134=24$，只能 $e=1$，故只查 $12\cdot67-10+1=795$。而 $m=69$ 时，$21e\le20$ 无正整数解。这个推理只对下一奇高已通过的情形成立。

十七连净行的势表按中段费用模 3 分开记账，得到 $m+19e\le140$。取正整数 $e\ge1$ 即得 $m\le121$。因此可在末项 $m=121$ 检验 $1443,\ldots,1448$ 六种指定数。任何更高奇高的超界都能逐步降到 121。以上为使用角部加强界之前的清单。新的角部证明已排除 $p\ge12m-7$，末项只余 1443 和 1444。高度和指定数的组合数不等于需要枚举的棋盘数，每个组合仍可能对应极多张棋盘。

## 5. Period and onset

[FinalAnchor.periods](extra/Strip/FinalAnchor.lean) additionally requires [AnchorMove.Second](Strip/AnchorMove.lean). Given both upper tests, write $m=3q+r$ with $0\le r<3$. For odd $m\ge25$ one obtains $H_3=12m-10$ and $H_2=34q+2+2[r=2]$. Then

$$
R(m)=3(H_3-H_2)-2m=34(3q+r)-36-102q-6[r=2]
=34r-36-6[r=2].
$$

For residues $1,3,5$ modulo six this is $-2,-36,26$, respectively. A positive even period must satisfy $3\mid2t$ because the difference of the integer gap values multiplied by three is $2t$. Hence $6\mid t$. Conversely multiples of six preserve all three values. At height 23 the three-colour upper test and the certified two-colour lower bound give $R(23)\le3(266-244)-46=20$. For every positive multiple of six, $23+t\ge29$ has value 26. This excludes all odd starting heights below 25. These implications do not establish the two hypotheses.
