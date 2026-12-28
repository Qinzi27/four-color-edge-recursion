import Strip.ThreeRows

/-!
# Explicit witnesses for height three

Reproduce using formal/witness/three.py. Unit labels retain their original
zero-based numbers. Every edge and boundary claim is a projection from
the actual three-row walk. The release tables are ordinary base-four rows.
-/
namespace Strip.Examples

open Grid ThreeRows

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace w15b2
-- .1X3X1X3X1X3X1.
def p0 : Pins 15 := pins 575666161160
def f0 (i : Fin 15) : Picture :=
  ([(0, 0, 0),
    (867414924, 610559099, 248434380),
    (0, 0, 0),
    (867414562, 610559128, 248434382),
    (0, 0, 0),
    (867403954, 610558232, 248434382),
    (0, 0, 0),
    (867312562, 610572568, 248434382),
    (0, 0, 0),
    (864596914, 610343192, 248434382),
    (0, 0, 0),
    (841200562, 614013208, 248434382),
    (0, 0, 0),
    (145994674, 555292952, 248434382),
    (0, 0, 0)] : List Picture).getD i.val (0,0,0)

-- .3XXXXXXXXXXXX3
def p1 : Pins 15 := pins 13194139533336
def f1 (i : Fin 15) : Picture :=
  ([(0, 0, 0),
    (867414962, 610559076, 248434382),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (598979506, 957946136, 248434382)] : List Picture).getD i.val (0,0,0)

-- ..1X3X1X3X1X3X1
def p2 : Pins 15 := pins 4605329289280
def f2 (i : Fin 15) : Picture :=
  ([(0, 0, 0),
    (0, 0, 0),
    (867414962, 610559048, 248434210),
    (0, 0, 0),
    (867414962, 610561304, 248432782),
    (0, 0, 0),
    (867414962, 610552088, 248390350),
    (0, 0, 0),
    (867414962, 611129624, 248024782),
    (0, 0, 0),
    (867414962, 608770328, 237162190),
    (0, 0, 0),
    (867414962, 756619544, 143576782),
    (0, 0, 0),
    (867414962, 756619544, 852414158)] : List Picture).getD i.val (0,0,0)

theorem impossible : ¬ (rect 15 2).can [p0,p1,p2] := by
  rintro ⟨w, ⟨u, init, x, e0, y, e1, z, e2, last⟩, stop⟩
  change z = w at last
  subst w
  have h1 : x 1 = 0 := e0.2.2.2 1 0 rfl
  have h3 : x 2 ≠ 0 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h1
  have h5 : x 2 ≠ 1 := (init 2) ▸ Ne.symm (e0.1 2)
  have h6 : x 3 = 2 := e0.2.2.2 3 2 rfl
  have h8 : x 4 ≠ 2 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h6
  have h9 : y 3 ≠ 2 := exclude (Ne.symm (e1.1 3)) h6
  have h10 : x 4 ≠ 1 := (init 4) ▸ Ne.symm (e0.1 4)
  have h11 : x 5 = 0 := e0.2.2.2 5 0 rfl
  have h13 : x 6 ≠ 0 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h11
  have h14 : y 5 ≠ 0 := exclude (Ne.symm (e1.1 5)) h11
  have h15 : x 6 ≠ 1 := (init 6) ▸ Ne.symm (e0.1 6)
  have h16 : x 7 = 2 := e0.2.2.2 7 2 rfl
  have h18 : x 8 ≠ 2 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h16
  have h19 : y 7 ≠ 2 := exclude (Ne.symm (e1.1 7)) h16
  have h20 : x 8 ≠ 1 := (init 8) ▸ Ne.symm (e0.1 8)
  have h21 : x 9 = 0 := e0.2.2.2 9 0 rfl
  have h23 : x 10 ≠ 0 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h21
  have h24 : y 9 ≠ 0 := exclude (Ne.symm (e1.1 9)) h21
  have h25 : x 10 ≠ 1 := (init 10) ▸ Ne.symm (e0.1 10)
  have h26 : x 11 = 2 := e0.2.2.2 11 2 rfl
  have h28 : x 12 ≠ 2 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h26
  have h29 : y 11 ≠ 2 := exclude (Ne.symm (e1.1 11)) h26
  have h30 : x 12 ≠ 1 := (init 12) ▸ Ne.symm (e0.1 12)
  have h31 : x 13 = 0 := e0.2.2.2 13 0 rfl
  have h34 : y 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h31
  have h37 : y 1 = 2 := e1.2.2.2 1 2 rfl
  have h38 : y 2 ≠ 2 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h37
  have h40 : y 14 = 2 := e1.2.2.2 14 2 rfl
  have h45 : z 2 = 0 := e2.2.2.2 2 0 rfl
  have h47 : z 3 ≠ 0 := exclude (Ne.symm (e2.2.1 2 3 rfl)) h45
  have h48 : z 3 ≠ 1 := stop 3
  have h49 : z 4 = 2 := e2.2.2.2 4 2 rfl
  have h51 : z 5 ≠ 2 := exclude (Ne.symm (e2.2.1 4 5 rfl)) h49
  have h52 : z 5 ≠ 1 := stop 5
  have h53 : z 6 = 0 := e2.2.2.2 6 0 rfl
  have h55 : z 7 ≠ 0 := exclude (Ne.symm (e2.2.1 6 7 rfl)) h53
  have h56 : z 7 ≠ 1 := stop 7
  have h57 : z 8 = 2 := e2.2.2.2 8 2 rfl
  have h59 : z 9 ≠ 2 := exclude (Ne.symm (e2.2.1 8 9 rfl)) h57
  have h60 : z 9 ≠ 1 := stop 9
  have h61 : z 10 = 0 := e2.2.2.2 10 0 rfl
  have h63 : z 11 ≠ 0 := exclude (Ne.symm (e2.2.1 10 11 rfl)) h61
  have h64 : z 11 ≠ 1 := stop 11
  have h65 : z 12 = 2 := e2.2.2.2 12 2 rfl
  have h67 : z 13 ≠ 2 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h65
  have h68 : z 13 ≠ 1 := stop 13
  have h69 : z 14 = 0 := e2.2.2.2 14 0 rfl
  have h74 : x 2 ≠ 2 := exclude (e0.2.1 2 3 rfl) h6
  have h77 : x 4 ≠ 0 := exclude (e0.2.1 4 5 rfl) h11
  have h80 : x 6 ≠ 2 := exclude (e0.2.1 6 7 rfl) h16
  have h83 : x 8 ≠ 0 := exclude (e0.2.1 8 9 rfl) h21
  have h86 : x 10 ≠ 2 := exclude (e0.2.1 10 11 rfl) h26
  have h89 : x 12 ≠ 0 := exclude (e0.2.1 12 13 rfl) h31
  have h96 : y 2 ≠ 0 := exclude (e2.1 2) h45
  have h97 : y 4 ≠ 2 := exclude (e2.1 4) h49
  have h98 : y 6 ≠ 0 := exclude (e2.1 6) h53
  have h99 : y 8 ≠ 2 := exclude (e2.1 8) h57
  have h100 : y 10 ≠ 0 := exclude (e2.1 10) h61
  have h101 : y 12 ≠ 2 := exclude (e2.1 12) h65
  have h102 : y 13 ≠ 2 := exclude (e1.2.1 13 14 rfl) h40
  have h108 : z 3 ≠ 2 := exclude (e2.2.1 3 4 rfl) h49
  have h111 : z 5 ≠ 0 := exclude (e2.2.1 5 6 rfl) h53
  have h114 : z 7 ≠ 2 := exclude (e2.2.1 7 8 rfl) h57
  have h117 : z 9 ≠ 0 := exclude (e2.2.1 9 10 rfl) h61
  have h120 : z 11 ≠ 2 := exclude (e2.2.1 11 12 rfl) h65
  have h123 : z 13 ≠ 0 := exclude (e2.2.1 13 14 rfl) h69
  have h125 : x 2 = 3 := only3 (x 2) h3 h5 h74
  have h126 : y 2 ≠ 3 := exclude (Ne.symm (e1.1 2)) h125
  have h127 : x 4 = 3 := only3 (x 4) h77 h10 h8
  have h128 : y 4 ≠ 3 := exclude (Ne.symm (e1.1 4)) h127
  have h129 : x 6 = 3 := only3 (x 6) h13 h15 h80
  have h130 : y 6 ≠ 3 := exclude (Ne.symm (e1.1 6)) h129
  have h131 : x 8 = 3 := only3 (x 8) h83 h20 h18
  have h132 : y 8 ≠ 3 := exclude (Ne.symm (e1.1 8)) h131
  have h133 : x 10 = 3 := only3 (x 10) h23 h25 h86
  have h134 : y 10 ≠ 3 := exclude (Ne.symm (e1.1 10)) h133
  have h135 : x 12 = 3 := only3 (x 12) h89 h30 h28
  have h136 : y 12 ≠ 3 := exclude (Ne.symm (e1.1 12)) h135
  have h138 : y 2 = 1 := only1 (y 2) h96 h38 h126
  have h139 : y 3 ≠ 1 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h138
  have h141 : z 3 = 3 := only3 (z 3) h47 h48 h108
  have h142 : z 5 = 3 := only3 (z 5) h111 h52 h51
  have h143 : z 7 = 3 := only3 (z 7) h55 h56 h114
  have h144 : z 9 = 3 := only3 (z 9) h117 h60 h59
  have h145 : z 11 = 3 := only3 (z 11) h63 h64 h120
  have h146 : z 13 = 3 := only3 (z 13) h123 h68 h67
  have h147 : y 3 ≠ 3 := exclude (e2.1 3) h141
  have h148 : y 5 ≠ 3 := exclude (e2.1 5) h142
  have h149 : y 7 ≠ 3 := exclude (e2.1 7) h143
  have h150 : y 9 ≠ 3 := exclude (e2.1 9) h144
  have h151 : y 11 ≠ 3 := exclude (e2.1 11) h145
  have h152 : y 13 ≠ 3 := exclude (e2.1 13) h146
  have h154 : y 3 = 0 := only0 (y 3) h139 h9 h147
  have h155 : y 4 ≠ 0 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h154
  have h156 : y 4 = 1 := only1 (y 4) h155 h97 h128
  have h157 : y 5 ≠ 1 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h156
  have h158 : y 5 = 2 := only2 (y 5) h14 h157 h148
  have h159 : y 6 ≠ 2 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h158
  have h160 : y 6 = 1 := only1 (y 6) h98 h159 h130
  have h161 : y 7 ≠ 1 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h160
  have h162 : y 7 = 0 := only0 (y 7) h161 h19 h149
  have h163 : y 8 ≠ 0 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h162
  have h164 : y 8 = 1 := only1 (y 8) h163 h99 h132
  have h165 : y 9 ≠ 1 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h164
  have h166 : y 9 = 2 := only2 (y 9) h24 h165 h150
  have h167 : y 10 ≠ 2 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h166
  have h168 : y 10 = 1 := only1 (y 10) h100 h167 h134
  have h169 : y 11 ≠ 1 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h168
  have h170 : y 11 = 0 := only0 (y 11) h169 h29 h151
  have h171 : y 12 ≠ 0 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h170
  have h172 : y 12 = 1 := only1 (y 12) h171 h101 h136
  have h173 : y 13 ≠ 1 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h172
  exact empty (y 13) h34 h173 h102 h152

theorem realized : attained 15 2 3 16 := by
  apply witness p0 p1 p2 [0, 2] f0 f1 f2
  · decide +kernel
  · decide +kernel
  · exact impossible
  · decide +kernel
  · decide +kernel
  · decide +kernel

end w15b2

namespace w15b3
-- 1414141414141..
def p0 : Pins 15 := pins 104715393121
def f0 (i : Fin 15) : Picture :=
  ([(214748366, 966367640, 590558003),
    (214748360, 966367646, 590558003),
    (214748396, 966367622, 590558003),
    (214748300, 966367718, 590558003),
    (214748876, 966367334, 590558003),
    (214747340, 966368870, 590558003),
    (214756556, 966362726, 590558003),
    (214731980, 966387302, 590558003),
    (214879436, 966288998, 590558003),
    (214486220, 966682214, 590558003),
    (216845516, 965109350, 590558003),
    (210554060, 971400806, 590558003),
    (583847116, 140928614, 590558003),
    (0, 0, 0),
    (0, 0, 0)] : List Picture).getD i.val (0,0,0)

-- XXXXXXXXXXXXX3.
def p1 : Pins 15 := pins 1649267441664
def f1 (i : Fin 15) : Picture :=
  ([(0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (147639500, 577136230, 187904819),
    (0, 0, 0)] : List Picture).getD i.val (0,0,0)

-- 4141414141414..
def p2 : Pins 15 := pins 287967331084
def f2 (i : Fin 15) : Picture :=
  ([(214748364, 966367643, 590558002),
    (214748364, 966367634, 590558011),
    (214748364, 966367670, 590557987),
    (214748364, 966367526, 590558131),
    (214748364, 966368102, 590557747),
    (214748364, 966365798, 590560051),
    (214748364, 966375014, 590553907),
    (214748364, 966338150, 590590771),
    (214748364, 966485606, 590492467),
    (214748364, 965895782, 591082291),
    (214748364, 968255078, 589509427),
    (214748364, 958817894, 598946611),
    (214748364, 996566630, 573780787),
    (0, 0, 0),
    (0, 0, 0)] : List Picture).getD i.val (0,0,0)

theorem impossible : ¬ (rect 15 3).can [p0,p1,p2] := by
  rintro ⟨w, ⟨u, init, x, e0, y, e1, z, e2, last⟩, stop⟩
  change z = w at last
  subst w
  have h0 : x 0 = 0 := e0.2.2.2 0 0 rfl
  have h3 : y 0 ≠ 0 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : x 1 = 3 := e0.2.2.2 1 3 rfl
  have h7 : y 1 ≠ 3 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : x 2 = 0 := e0.2.2.2 2 0 rfl
  have h11 : y 2 ≠ 0 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : x 3 = 3 := e0.2.2.2 3 3 rfl
  have h15 : y 3 ≠ 3 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : x 4 = 0 := e0.2.2.2 4 0 rfl
  have h19 : y 4 ≠ 0 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : x 5 = 3 := e0.2.2.2 5 3 rfl
  have h23 : y 5 ≠ 3 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : x 6 = 0 := e0.2.2.2 6 0 rfl
  have h27 : y 6 ≠ 0 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : x 7 = 3 := e0.2.2.2 7 3 rfl
  have h31 : y 7 ≠ 3 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : x 8 = 0 := e0.2.2.2 8 0 rfl
  have h35 : y 8 ≠ 0 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : x 9 = 3 := e0.2.2.2 9 3 rfl
  have h39 : y 9 ≠ 3 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : x 10 = 0 := e0.2.2.2 10 0 rfl
  have h43 : y 10 ≠ 0 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : x 11 = 3 := e0.2.2.2 11 3 rfl
  have h47 : y 11 ≠ 3 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : x 12 = 0 := e0.2.2.2 12 0 rfl
  have h51 : y 12 ≠ 0 := exclude (Ne.symm (e1.1 12)) h48
  have h54 : y 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h55 : y 13 = 2 := e1.2.2.2 13 2 rfl
  have h59 : z 0 = 3 := e2.2.2.2 0 3 rfl
  have h62 : z 1 = 0 := e2.2.2.2 1 0 rfl
  have h65 : z 2 = 3 := e2.2.2.2 2 3 rfl
  have h68 : z 3 = 0 := e2.2.2.2 3 0 rfl
  have h71 : z 4 = 3 := e2.2.2.2 4 3 rfl
  have h74 : z 5 = 0 := e2.2.2.2 5 0 rfl
  have h77 : z 6 = 3 := e2.2.2.2 6 3 rfl
  have h80 : z 7 = 0 := e2.2.2.2 7 0 rfl
  have h83 : z 8 = 3 := e2.2.2.2 8 3 rfl
  have h86 : z 9 = 0 := e2.2.2.2 9 0 rfl
  have h89 : z 10 = 3 := e2.2.2.2 10 3 rfl
  have h92 : z 11 = 0 := e2.2.2.2 11 0 rfl
  have h95 : z 12 = 3 := e2.2.2.2 12 3 rfl
  have h115 : y 0 ≠ 3 := exclude (e2.1 0) h59
  have h116 : y 1 ≠ 0 := exclude (e2.1 1) h62
  have h117 : y 2 ≠ 3 := exclude (e2.1 2) h65
  have h118 : y 3 ≠ 0 := exclude (e2.1 3) h68
  have h119 : y 4 ≠ 3 := exclude (e2.1 4) h71
  have h120 : y 5 ≠ 0 := exclude (e2.1 5) h74
  have h121 : y 6 ≠ 3 := exclude (e2.1 6) h77
  have h122 : y 7 ≠ 0 := exclude (e2.1 7) h80
  have h123 : y 8 ≠ 3 := exclude (e2.1 8) h83
  have h124 : y 9 ≠ 0 := exclude (e2.1 9) h86
  have h125 : y 10 ≠ 3 := exclude (e2.1 10) h89
  have h126 : y 11 ≠ 0 := exclude (e2.1 11) h92
  have h127 : y 12 ≠ 2 := exclude (e1.2.1 12 13 rfl) h55
  have h128 : y 12 ≠ 3 := exclude (e2.1 12) h95
  have h150 : y 0 = 2 := only2 (y 0) h3 h54 h115
  have h151 : y 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h150
  have h152 : y 1 = 1 := only1 (y 1) h116 h151 h7
  have h153 : y 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h152
  have h154 : y 2 = 2 := only2 (y 2) h11 h153 h117
  have h155 : y 3 ≠ 2 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h154
  have h156 : y 3 = 1 := only1 (y 3) h118 h155 h15
  have h157 : y 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h156
  have h158 : y 4 = 2 := only2 (y 4) h19 h157 h119
  have h159 : y 5 ≠ 2 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h158
  have h160 : y 5 = 1 := only1 (y 5) h120 h159 h23
  have h161 : y 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h160
  have h162 : y 6 = 2 := only2 (y 6) h27 h161 h121
  have h163 : y 7 ≠ 2 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h162
  have h164 : y 7 = 1 := only1 (y 7) h122 h163 h31
  have h165 : y 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h164
  have h166 : y 8 = 2 := only2 (y 8) h35 h165 h123
  have h167 : y 9 ≠ 2 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h166
  have h168 : y 9 = 1 := only1 (y 9) h124 h167 h39
  have h169 : y 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h168
  have h170 : y 10 = 2 := only2 (y 10) h43 h169 h125
  have h171 : y 11 ≠ 2 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h170
  have h172 : y 11 = 1 := only1 (y 11) h126 h171 h47
  have h173 : y 12 ≠ 1 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h172
  exact empty (y 12) h51 h173 h127 h128

theorem realized : attained 15 3 3 27 := by
  apply witness p0 p1 p2 [0, 2, 3] f0 f1 f2
  · decide +kernel
  · decide +kernel
  · exact impossible
  · decide +kernel
  · decide +kernel
  · decide +kernel

end w15b3

namespace w18b2
-- 131313131313131313
def p0 : Pins 18 := pins 7148570837096025
def f0 (i : Fin 18) : Picture :=
  ([(36650387595, 59556879836, 9162596898),
    (36650387596, 59556879835, 9162596898),
    (36650387640, 59556879815, 9162596898),
    (36650387656, 59556879799, 9162596898),
    (36650388360, 59556879479, 9162596898),
    (36650388616, 59556879223, 9162596898),
    (36650399880, 59556874103, 9162596898),
    (36650403976, 59556870007, 9162596898),
    (36650584200, 59556788087, 9162596898),
    (36650649736, 59556722551, 9162596898),
    (36653533320, 59555411831, 9162596898),
    (36654581896, 59554363255, 9162596898),
    (36700719240, 59533391735, 9162596898),
    (36717496456, 59516614519, 9162596898),
    (37455693960, 59181070199, 9162596898),
    (37724129416, 58912634743, 9162596898),
    (49535289480, 53543925623, 9162596898),
    (53830256776, 49248958327, 9162596898)] : List Picture).getD i.val (0,0,0)

-- XXXXXXXXXXXXXXXXXX
def p1 : Pins 18 := pins 0
def f1 (i : Fin 18) : Picture :=
  ([(0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0)] : List Picture).getD i.val (0,0,0)

-- 313131313131313131
def p2 : Pins 18 := pins 3145371168322251
def f2 (i : Fin 18) : Picture :=
  ([(36650387592, 59556879838, 9162596899),
    (36650387592, 59556879827, 9162596910),
    (36650387592, 59556879847, 9162596914),
    (36650387592, 59556879671, 9162597090),
    (36650387592, 59556879991, 9162597154),
    (36650387592, 59556877175, 9162599970),
    (36650387592, 59556882295, 9162600994),
    (36650387592, 59556837239, 9162646050),
    (36650387592, 59556919159, 9162662434),
    (36650387592, 59556198263, 9163383330),
    (36650387592, 59557508983, 9163645474),
    (36650387592, 59545974647, 9175179810),
    (36650387592, 59566946167, 9179374114),
    (36650387592, 59382396791, 9363923490),
    (36650387592, 59717941111, 9431032354),
    (36650387592, 56765151095, 12383822370),
    (36650387592, 62133860215, 13457564194),
    (36650387592, 14889219959, 60702204450)] : List Picture).getD i.val (0,0,0)

theorem impossible : ¬ (rect 18 2).can [p0,p1,p2] := by
  rintro ⟨w, ⟨u, init, x, e0, y, e1, z, e2, last⟩, stop⟩
  change z = w at last
  subst w
  have h0 : x 0 = 0 := e0.2.2.2 0 0 rfl
  have h3 : y 0 ≠ 0 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : x 1 = 2 := e0.2.2.2 1 2 rfl
  have h7 : y 1 ≠ 2 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : x 2 = 0 := e0.2.2.2 2 0 rfl
  have h11 : y 2 ≠ 0 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : x 3 = 2 := e0.2.2.2 3 2 rfl
  have h15 : y 3 ≠ 2 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : x 4 = 0 := e0.2.2.2 4 0 rfl
  have h19 : y 4 ≠ 0 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : x 5 = 2 := e0.2.2.2 5 2 rfl
  have h23 : y 5 ≠ 2 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : x 6 = 0 := e0.2.2.2 6 0 rfl
  have h27 : y 6 ≠ 0 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : x 7 = 2 := e0.2.2.2 7 2 rfl
  have h31 : y 7 ≠ 2 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : x 8 = 0 := e0.2.2.2 8 0 rfl
  have h35 : y 8 ≠ 0 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : x 9 = 2 := e0.2.2.2 9 2 rfl
  have h39 : y 9 ≠ 2 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : x 10 = 0 := e0.2.2.2 10 0 rfl
  have h43 : y 10 ≠ 0 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : x 11 = 2 := e0.2.2.2 11 2 rfl
  have h47 : y 11 ≠ 2 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : x 12 = 0 := e0.2.2.2 12 0 rfl
  have h51 : y 12 ≠ 0 := exclude (Ne.symm (e1.1 12)) h48
  have h52 : x 13 = 2 := e0.2.2.2 13 2 rfl
  have h55 : y 13 ≠ 2 := exclude (Ne.symm (e1.1 13)) h52
  have h56 : x 14 = 0 := e0.2.2.2 14 0 rfl
  have h59 : y 14 ≠ 0 := exclude (Ne.symm (e1.1 14)) h56
  have h60 : x 15 = 2 := e0.2.2.2 15 2 rfl
  have h63 : y 15 ≠ 2 := exclude (Ne.symm (e1.1 15)) h60
  have h64 : x 16 = 0 := e0.2.2.2 16 0 rfl
  have h67 : y 16 ≠ 0 := exclude (Ne.symm (e1.1 16)) h64
  have h68 : x 17 = 2 := e0.2.2.2 17 2 rfl
  have h70 : y 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h68
  have h71 : y 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h72 : y 17 ≠ 1 := e1.2.2.1 17 (by decide)
  have h73 : z 0 = 2 := e2.2.2.2 0 2 rfl
  have h76 : z 1 = 0 := e2.2.2.2 1 0 rfl
  have h79 : z 2 = 2 := e2.2.2.2 2 2 rfl
  have h82 : z 3 = 0 := e2.2.2.2 3 0 rfl
  have h85 : z 4 = 2 := e2.2.2.2 4 2 rfl
  have h88 : z 5 = 0 := e2.2.2.2 5 0 rfl
  have h91 : z 6 = 2 := e2.2.2.2 6 2 rfl
  have h94 : z 7 = 0 := e2.2.2.2 7 0 rfl
  have h97 : z 8 = 2 := e2.2.2.2 8 2 rfl
  have h100 : z 9 = 0 := e2.2.2.2 9 0 rfl
  have h103 : z 10 = 2 := e2.2.2.2 10 2 rfl
  have h106 : z 11 = 0 := e2.2.2.2 11 0 rfl
  have h109 : z 12 = 2 := e2.2.2.2 12 2 rfl
  have h112 : z 13 = 0 := e2.2.2.2 13 0 rfl
  have h115 : z 14 = 2 := e2.2.2.2 14 2 rfl
  have h118 : z 15 = 0 := e2.2.2.2 15 0 rfl
  have h121 : z 16 = 2 := e2.2.2.2 16 2 rfl
  have h124 : z 17 = 0 := e2.2.2.2 17 0 rfl
  have h145 : y 0 ≠ 2 := exclude (e2.1 0) h73
  have h146 : y 1 ≠ 0 := exclude (e2.1 1) h76
  have h147 : y 2 ≠ 2 := exclude (e2.1 2) h79
  have h148 : y 3 ≠ 0 := exclude (e2.1 3) h82
  have h149 : y 4 ≠ 2 := exclude (e2.1 4) h85
  have h150 : y 5 ≠ 0 := exclude (e2.1 5) h88
  have h151 : y 6 ≠ 2 := exclude (e2.1 6) h91
  have h152 : y 7 ≠ 0 := exclude (e2.1 7) h94
  have h153 : y 8 ≠ 2 := exclude (e2.1 8) h97
  have h154 : y 9 ≠ 0 := exclude (e2.1 9) h100
  have h155 : y 10 ≠ 2 := exclude (e2.1 10) h103
  have h156 : y 11 ≠ 0 := exclude (e2.1 11) h106
  have h157 : y 12 ≠ 2 := exclude (e2.1 12) h109
  have h158 : y 13 ≠ 0 := exclude (e2.1 13) h112
  have h159 : y 14 ≠ 2 := exclude (e2.1 14) h115
  have h160 : y 15 ≠ 0 := exclude (e2.1 15) h118
  have h161 : y 16 ≠ 2 := exclude (e2.1 16) h121
  have h162 : y 17 ≠ 0 := exclude (e2.1 17) h124
  have h182 : y 0 = 3 := only3 (y 0) h3 h71 h145
  have h183 : y 1 ≠ 3 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h182
  have h184 : y 1 = 1 := only1 (y 1) h146 h7 h183
  have h185 : y 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h184
  have h186 : y 2 = 3 := only3 (y 2) h11 h185 h147
  have h187 : y 3 ≠ 3 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h186
  have h188 : y 3 = 1 := only1 (y 3) h148 h15 h187
  have h189 : y 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h188
  have h190 : y 4 = 3 := only3 (y 4) h19 h189 h149
  have h191 : y 5 ≠ 3 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h190
  have h192 : y 5 = 1 := only1 (y 5) h150 h23 h191
  have h193 : y 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h192
  have h194 : y 6 = 3 := only3 (y 6) h27 h193 h151
  have h195 : y 7 ≠ 3 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h194
  have h196 : y 7 = 1 := only1 (y 7) h152 h31 h195
  have h197 : y 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h196
  have h198 : y 8 = 3 := only3 (y 8) h35 h197 h153
  have h199 : y 9 ≠ 3 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h198
  have h200 : y 9 = 1 := only1 (y 9) h154 h39 h199
  have h201 : y 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h200
  have h202 : y 10 = 3 := only3 (y 10) h43 h201 h155
  have h203 : y 11 ≠ 3 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h202
  have h204 : y 11 = 1 := only1 (y 11) h156 h47 h203
  have h205 : y 12 ≠ 1 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h204
  have h206 : y 12 = 3 := only3 (y 12) h51 h205 h157
  have h207 : y 13 ≠ 3 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h206
  have h208 : y 13 = 1 := only1 (y 13) h158 h55 h207
  have h209 : y 14 ≠ 1 := exclude (Ne.symm (e1.2.1 13 14 rfl)) h208
  have h210 : y 14 = 3 := only3 (y 14) h59 h209 h159
  have h211 : y 15 ≠ 3 := exclude (Ne.symm (e1.2.1 14 15 rfl)) h210
  have h212 : y 15 = 1 := only1 (y 15) h160 h63 h211
  have h213 : y 16 ≠ 1 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h212
  have h214 : y 16 = 3 := only3 (y 16) h67 h213 h161
  have h215 : y 17 ≠ 3 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h214
  exact empty (y 17) h162 h72 h70 h215

theorem realized : attained 18 2 3 36 := by
  apply witness p0 p1 p2 [0, 2] f0 f1 f2
  · decide +kernel
  · decide +kernel
  · exact impossible
  · decide +kernel
  · decide +kernel
  · decide +kernel

end w18b2

theorem both18 : attained 18 3 3 36 := by
  obtain ⟨w, rows, ok, weight⟩ := w18b2.realized
  exact ⟨w, rows, rect_minimal_mono 18 2 3 (by decide) w ok, weight⟩

theorem lower : 16 ≤ optimum 15 2 3 ∧ 27 ≤ optimum 15 3 3 ∧
    36 ≤ optimum 18 2 3 ∧ 36 ≤ optimum 18 3 3 :=
  ⟨(optimum_spec 15 2 3 (by decide) (by decide) (by decide)).2 _ w15b2.realized,
   (optimum_spec 15 3 3 (by decide) (by decide) (by decide)).2 _ w15b3.realized,
   (optimum_spec 18 2 3 (by decide) (by decide) (by decide)).2 _ w18b2.realized,
   (optimum_spec 18 3 3 (by decide) (by decide) (by decide)).2 _ both18⟩

end Strip.Examples
