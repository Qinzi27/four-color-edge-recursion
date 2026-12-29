# Width 18 · 2,079 local colour exclusions

[Grid projection](search/PaletteGrid.lean) · [Local statement](search/PaletteView.lean) · [Proof reconstruction](search/PaletteProof.lean) · [Application](search/PaletteTransfer.lean) · [Build](search/check_palette.py) · [Report](../../outputs/odd-formal-palette-2026-12-29-r1.json)

**Lean result.** A real board of height at least 23 with a critical layout and more than two pins admits one normalized missing colour for which neither end can match any listed forbidden prefix. This is `Strip.PaletteTransfer.avoids`. It applies in particular to a purported board with $p=12m-8$ pins. The new proof checks the colour rejections on actual coordinates. It does not establish that the geometric enumeration of exceptional ends is exhaustive.

**中文结论。** 三色棋盘上至少有一种指定格没有用到的颜色。统一重命名后，缺色为 0 或 3。对这个缺色，临界树从两端、左右任一方向读入，都不可能命中下面的禁形表。Lean 核对了整张表的颜色反证，还需证明每个几何例外在两种缺色下都会命中表中某项。两种缺色可以命中表中不同的项。

## 1. Reading the actual board · 实际棋盘的坐标

Use one-based coordinates $1\le r\le H\le11$, $1\le c\le W$, where $W=10$ for a half-window and $W=18$ for the entire width. Put $x=20r+c$. Thus $21\le x\le238<300$. Horizontal neighbours differ by one and vertical neighbours by twenty. Residues zero and nineteen of the address are reserved for the side frame. From the top row subtracting twenty reaches row zero, the top frame. The last input row supplies neighbours but emits no four-way constraint. The four choices of end and side are validated by [PaletteCoordinates](search/PaletteCoordinates.lean).

If $b_r$ is the row word with column one as its low bit, encode $A=\sum_{r=1}^H b_r 2^{20r+1}$. Recover the tree bit at $x$ by $\lfloor A/2^x\rfloor\bmod 2$. The first checked prefix has $(W,H,D)=(18,6,0)$ and words $(0,131070,65538,65538,81906,74898)$. Its mask is

$$
131070\cdot2^{41}+65538\cdot2^{61}+65538\cdot2^{81}+81906\cdot2^{101}
+74898\cdot2^{121}=199113244513135843996065834877228941312000.
$$

For instance $57=20\cdot2+17$ is a tree vertex. Its neighbours at $37=57-20$ and $56=57-1$ must receive different readings. Replacing the mask by zero destroys the premise of this particular derivation.

| Colour object | Index of the four-valued function $s$ |
|---|---:|
| Frame after renaming | 0 |
| Visible non-tree site $x$ touching a tree site | $x$ |
| Possible colour when releasing that site | $300+x$ |
| Label between sites $x$ and $y$ | $1000+300\min(x,y)+\max(x,y)$ |

The ranges are disjoint. Division and remainder by 300 recover the two endpoint addresses after subtracting 1000. A tree edge has the same reading in the opposite direction. Across the open cut the visible endpoint has the smaller address, so the label is read in the correct direction even when the invisible endpoint is a pin.

For a real critical tree the function $s$ is built from [LocalNine.palette](Strip/LocalNine.lean). The tree cannot occupy a corner. This matters because two distinct frame directions would otherwise give the same reading, zero. Every contact of the same pin uses the same address. A release supplies a colour different from the pin and all its retained pinned neighbours, also avoiding the frame on the rim. Two separate releases are not required to work in one completion.

中文说明。这里用 $s(300+x)$ 表示撤销第 $x$ 格指定时可以换入的颜色。对每个指定分别选取一个见证。只有原指定色及边标号在接触之间共享。若把所有释放色也当作须同时完成的一张棋盘，会错误地加强约束。角格处另需临界树的角格排除引理，不能只用盘内四邻的互异性。

## 2. Reconstructing proofs · 逐条恢复证明

[prepare.py](search/prepare.py) reproduces the [external search](README.md) and its input and proof digests. [independent.py](search/independent.py) enumerates contacts by target and verifies the original clause multiset for each refutation. Lean receives a proposed contradiction for an explicit tuple $(W,H,A,D)$. It does not receive an assumption that the solver or the encoding is correct.

For a variable $i$ with colour $a$, the positive literal $4i+a+1$ means $s(x_i)=a$. The following are the only initial facts used.

1. An allowed domain is proved by the four cases in $\mathrm{Fin}\,4$, supplying the excluded cases from the view. The frame has value 0. A pin cannot take the missing colour, and a rim pin and its replacement cannot take 0.
2. Negative pairs within a variable use uniqueness of its value. A negative pair across two variables must use the same colour and follows from an actual inequality. Each such inequality is checked at the proposed coordinates as a four-way reading, adjacent pins, change of the released pin or avoidance of a retained neighbour.
3. Each new clause is proved by assuming the negations of its literals. For each hinted earlier clause, all but one literal have already been refuted, so the last one is forced. A clause with every literal refuted implies false. [PropTrace](../Strip/PropTrace.lean) builds ordinary proof terms from these deductions. The final clause is empty.

For the 2,079 rejected prefixes, the input includes 4,517,009 initial clauses and 1,753,153 propagation hints. Tracing backwards from the final contradictions retains 287,752 initial clauses and 1,095,490 propagation hints. Dropping unused facts changes neither the stated masks nor the need for a kernel proof. The 574 satisfying solver calls have no role as proofs of existence of a board.

| Visible rows | $W=10,D=0$ | $W=10,D=3$ | $W=18,D=0$ | $W=18,D=3$ |
|---:|---:|---:|---:|---:|
| 4 | 77 | 131 | 421 | 506 |
| 6 | 178 | 20 | 458 | 101 |
| 8 | 20 | 24 | 68 | 56 |
| 10 | 4 | 0 | 2 | 0 |
| 11 | 0 | 0 | 12 | 1 |
| Total | 279 | 175 | 961 | 664 |

The sum is $279+175+961+664=2079$. One prefix can occur in many windows. The number of prefixes is unrelated to the number of height tests. The list proof uses $43\cdot48+15=2079$ ordinary case theorems, [list concatenation](search/PaletteList.lean) and a kernel reduction of its length. Each case has its own axiom query. Ten additional queries cover the aggregate and its application.

## 3. Exact use and remaining work · 怎样用于上界

Let $K$ be a critical tree on a real minimal board. A hit of missing colour $D$ at an end means that some entry of the list for $D$ agrees with every visible tree bit in some horizontal orientation. The projection theorem would give a view satisfying this entry. The corresponding proof rules out the view. This proves absence of hits for the one missing colour chosen on the whole board.

For $p=12m-8$ we have $36m+2-3p=26$. The [structural implication](Strip/EndShapeTests.lean) produces a medium or expensive exception on one of the ends. The remaining statement `PaletteTransfer.Cover` says that each such exception, with its half budgets, rectangle exclusion and critical-layout hypotheses, yields hits for both $D=0$ and $D=3$. This would contradict the preceding theorem. The [transfer](search/PaletteTransfer.lean) then gives $H_3(m,18)\le12m-9$ for every $m\ge23$ and verifies the six upper entries of the [twenty-count list](MIDDLE.md). The missing coverage proof includes completeness of the half-window generation, the seam pairing, reflections, and the classification of survivors.

如果补齐覆盖，完整三色公式仍须排除下档 $12m-9$ 的 14 组。只求周期与最早起点，可再省去 $(23,267)$，剩下 $14-1=13$ 组及二色上界。当前仍按 20 组和 19 组记录。这里的局部掩码覆盖和早期手证的几何前提是两个不同命题。后者在三色递推中已经消除。

## 4. Checking the matches · 外部逐项复核

[verify_hits.py](verify_hits.py) reads the generated Lean declarations and decodes each table entry by repeated division. It takes the same traversed half-window sets and recombines them using ten columns from the first half and eight from the second, checking both shared columns explicitly. It then looks up the two forbidden prefixes without calling a solver. [The resulting matches](../../outputs/odd-palette-hits-2026-12-29-r1.json) are an external check on a finite set of outputs. Both the selection of candidates and the completeness of the C++ enumeration still matter.

| Candidate set | Tested | Both missing colours hit | Retained |
|---|---:|---:|---:|
| A, $7+7$ | 285 | 260 | 25 |
| A, $6+8$ | 64 | 30 | 34 |
| B, first half at most 6 | 6 | 6 | 0 |
| B, first half at most 7 | 644 | 628 | 16 |
| B, $7+9$ | 234 | 234 | 0 |
| B, $8+8$ | 2,701 | 2,701 | 0 |
| Total including overlaps | 3,934 | 3,859 | 75 |

For example the first $7+7$ rejection has six initial rows as in section 1 followed by five copies of 74898. For missing colour 0, entry 0 matches the first six rows. For missing colour 3, entry 1 matches the first four rows. Of the 75 retained occurrences, 16 are first halves used for the next pairing. The 59 A occurrences are handled by the row-six and touched-column conditions, with one excluded rectangle. See the [end analysis](README.md).

逐次计数为 $260+30+6+628+234+2701=3859$。去掉不同预算重复产生的同一宽度和同一掩码，余下 3,711 个窗口。对每个缺色只取第一个匹配的短前缀，共用到 2,065 项。其余 $2079-2065=14$ 项仍各有自己的反证。该表复核的是已枚举的掩码，不能代替对所有实际临界布局的覆盖证明。

## 5. Reproduction · 复算

Use the Lean 4.22.0 distribution, its bundled CaDiCaL 2.1.2, Python 3.10 or later and a C++17 compiler. The reference transcript is pinned. A different valid trace needs its own review and digest. From the repository root, with the Lean binary directory in $B$, run

~~~sh
python3 -B -O formal/shapes/search/check_palette.py \
  --lean "$B/lean" --cadical "$B/cadical" --keep proof-build
python3 -B -O formal/shapes/verify_hits.py --build proof-build \
  --check outputs/odd-palette-hits-2026-12-29-r1.json
~~~

The optional directory must be new. It contains the individual statements in the numbered Lean modules, the combined table in `PaletteAll.lean`, and the original solver transactions under `raw/`. Without this option they are generated in a temporary directory. The source checks and the transitive dependency checks are separate. Negative controls replace the mask by zero and remove the final clause of a trace. The first original proof must cease to type-check and the second derivation must fail. A failed run cannot be counted as an exclusion.
