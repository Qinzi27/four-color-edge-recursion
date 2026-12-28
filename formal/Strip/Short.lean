import Strip.Fixed

/-!
# Explicit fixed-board witnesses at heights 5, 7, 9

Regenerate using formal/witness/fixed.py. The row digits are
least-significant first. All local units refer to the original trace.
-/
namespace Strip.Short

open Grid ThreeRows

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

namespace w15b2h5

-- 3X1..3XXXX13X1.
def p0 : Pins 15 := pins 576599457859
def f0 (i : Fin 15) : List Nat :=
  ([[864762059, 757895580, 105264699, 748448914, 188451640],
    [],
    [864762658, 757895556, 105264699, 748448914, 188451640],
    [],
    [],
    [864758990, 757903796, 105258523, 748446898, 188452552],
    [],
    [],
    [],
    [],
    [867354830, 757903796, 105258523, 748446898, 188452552],
    [852412622, 656716212, 240000539, 615802034, 248221384],
    [],
    [143575246, 556052916, 240000539, 615802034, 248221384],
    []] : List (List Nat)).getD i.val []

-- 1XX3.1X31X31XX3
def p1 : Pins 15 := pins 13205973796353
def f1 (i : Fin 15) : List Nat :=
  ([[864762062, 757895571, 105264696, 748448914, 188451640],
    [],
    [],
    [864761998, 757896036, 105264699, 748448914, 188451640],
    [],
    [864762062, 757894580, 105255451, 748446898, 188452552],
    [],
    [864782542, 757883316, 105258523, 748446898, 188452552],
    [864602318, 757182900, 105258523, 748446898, 188452552],
    [],
    [864995534, 756593076, 105258523, 748446898, 188452552],
    [864995534, 610578868, 248389147, 615802034, 248221384],
    [],
    [],
    [596560078, 958706100, 240000539, 615802034, 248221384]] : List (List Nat)).getD i.val []

-- .3X13XX13X1.3X1
def p2 : Pins 15 := pins 4605331124760
def f2 (i : Fin 15) : List Nat :=
  ([[],
    [864762062, 757895604, 105264686, 748448915, 188451640],
    [],
    [864762062, 757895604, 105264715, 748448914, 188451640],
    [864762062, 757895604, 105265947, 748446898, 188452552],
    [],
    [],
    [864762062, 757895604, 105270811, 748479666, 188452552],
    [864995534, 757379508, 105455131, 748446898, 188452552],
    [],
    [864995534, 757379508, 114433563, 746874034, 188452552],
    [],
    [864995534, 757379508, 189668891, 615802034, 248221384],
    [],
    [864995534, 757379508, 843980315, 615802034, 248221384]] : List (List Nat)).getD i.val []

-- .1X31X3.1XX31X3
def p3 : Pins 15 := pins 13288646383112
def f3 (i : Fin 15) : List Nat :=
  ([[],
    [864762062, 757895604, 105264667, 748448900, 188451643],
    [],
    [864762062, 757895604, 105264667, 748448866, 188451720],
    [864762062, 757895604, 105264667, 748446130, 188451016],
    [],
    [864762062, 757895604, 105260571, 748476594, 188452552],
    [],
    [864995534, 757379508, 105782811, 747857074, 188255944],
    [],
    [],
    [864995534, 757379508, 105782811, 753165490, 193695432],
    [864995534, 757379508, 105782811, 565470386, 147558088],
    [],
    [864995534, 757379508, 105782811, 951346354, 248221384]] : List (List Nat)).getD i.val []

-- .3XXXX1..3XXXX1
def p4 : Pins 15 := pins 4398449426456
def f4 (i : Fin 15) : List Nat :=
  ([[],
    [864762062, 757895604, 105264667, 748448946, 188451628],
    [],
    [],
    [],
    [],
    [864762062, 757895604, 105264667, 748448946, 188429000],
    [],
    [],
    [864995534, 757379508, 105782811, 750019762, 186879688],
    [],
    [],
    [],
    [],
    [864995534, 757379508, 105782811, 750019762, 852201160]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 15 2).can [p0, p1, p2, p3, p4] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, last⟩, stop⟩
  change r4 = w at last
  subst w
  have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
  have h2 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
  have h4 : r0 1 ≠ 1 := (init 1) ▸ Ne.symm (e0.1 1)
  have h5 : r0 2 = 0 := e0.2.2.2 2 0 rfl
  have h8 : r1 2 ≠ 0 := exclude (Ne.symm (e1.1 2)) h5
  have h11 : r0 5 = 2 := e0.2.2.2 5 2 rfl
  have h13 : r0 6 ≠ 2 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h11
  have h15 : r0 6 ≠ 1 := (init 6) ▸ Ne.symm (e0.1 6)
  have h16 : r0 7 ≠ 1 := (init 7) ▸ Ne.symm (e0.1 7)
  have h17 : r0 8 ≠ 1 := (init 8) ▸ Ne.symm (e0.1 8)
  have h18 : r0 9 ≠ 1 := (init 9) ▸ Ne.symm (e0.1 9)
  have h19 : r0 10 = 0 := e0.2.2.2 10 0 rfl
  have h23 : r0 11 = 2 := e0.2.2.2 11 2 rfl
  have h25 : r0 12 ≠ 2 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h23
  have h27 : r0 12 ≠ 1 := (init 12) ▸ Ne.symm (e0.1 12)
  have h28 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h31 : r1 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h28
  have h33 : r1 0 = 0 := e1.2.2.2 0 0 rfl
  have h35 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h33
  have h37 : r1 3 = 2 := e1.2.2.2 3 2 rfl
  have h40 : r1 5 = 0 := e1.2.2.2 5 0 rfl
  have h41 : r1 6 ≠ 0 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h40
  have h42 : r2 5 ≠ 0 := exclude (Ne.symm (e2.1 5)) h40
  have h43 : r1 7 = 2 := e1.2.2.2 7 2 rfl
  have h46 : r1 8 = 0 := e1.2.2.2 8 0 rfl
  have h47 : r1 9 ≠ 0 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h46
  have h49 : r1 10 = 2 := e1.2.2.2 10 2 rfl
  have h51 : r1 11 = 0 := e1.2.2.2 11 0 rfl
  have h52 : r1 12 ≠ 0 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h51
  have h54 : r1 14 = 2 := e1.2.2.2 14 2 rfl
  have h58 : r2 1 = 2 := e2.2.2.2 1 2 rfl
  have h59 : r2 2 ≠ 2 := exclude (Ne.symm (e2.2.1 1 2 rfl)) h58
  have h61 : r2 3 = 0 := e2.2.2.2 3 0 rfl
  have h64 : r2 4 = 2 := e2.2.2.2 4 2 rfl
  have h65 : r2 5 ≠ 2 := exclude (Ne.symm (e2.2.1 4 5 rfl)) h64
  have h67 : r2 7 = 0 := e2.2.2.2 7 0 rfl
  have h69 : r2 8 = 2 := e2.2.2.2 8 2 rfl
  have h70 : r2 9 ≠ 2 := exclude (Ne.symm (e2.2.1 8 9 rfl)) h69
  have h72 : r2 10 = 0 := e2.2.2.2 10 0 rfl
  have h73 : r3 10 ≠ 0 := exclude (Ne.symm (e3.1 10)) h72
  have h74 : r2 12 = 2 := e2.2.2.2 12 2 rfl
  have h75 : r2 13 ≠ 2 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h74
  have h77 : r2 14 = 0 := e2.2.2.2 14 0 rfl
  have h81 : r3 1 = 0 := e3.2.2.2 1 0 rfl
  have h82 : r3 2 ≠ 0 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h81
  have h84 : r3 3 = 2 := e3.2.2.2 3 2 rfl
  have h85 : r4 3 ≠ 2 := exclude (Ne.symm (e4.1 3)) h84
  have h86 : r3 4 = 0 := e3.2.2.2 4 0 rfl
  have h87 : r3 5 ≠ 0 := exclude (Ne.symm (e3.2.1 4 5 rfl)) h86
  have h88 : r4 4 ≠ 0 := exclude (Ne.symm (e4.1 4)) h86
  have h89 : r3 6 = 2 := e3.2.2.2 6 2 rfl
  have h92 : r3 8 = 0 := e3.2.2.2 8 0 rfl
  have h93 : r3 9 ≠ 0 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h92
  have h95 : r3 11 = 2 := e3.2.2.2 11 2 rfl
  have h96 : r4 11 ≠ 2 := exclude (Ne.symm (e4.1 11)) h95
  have h97 : r3 12 = 0 := e3.2.2.2 12 0 rfl
  have h98 : r3 13 ≠ 0 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h97
  have h99 : r4 12 ≠ 0 := exclude (Ne.symm (e4.1 12)) h97
  have h100 : r3 14 = 2 := e3.2.2.2 14 2 rfl
  have h104 : r4 1 = 2 := e4.2.2.2 1 2 rfl
  have h106 : r4 2 ≠ 2 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h104
  have h107 : r4 2 ≠ 1 := stop 2
  have h108 : r4 3 ≠ 1 := stop 3
  have h109 : r4 4 ≠ 1 := stop 4
  have h110 : r4 5 ≠ 1 := stop 5
  have h111 : r4 6 = 0 := e4.2.2.2 6 0 rfl
  have h116 : r4 9 = 2 := e4.2.2.2 9 2 rfl
  have h118 : r4 10 ≠ 2 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h116
  have h119 : r4 10 ≠ 1 := stop 10
  have h120 : r4 11 ≠ 1 := stop 11
  have h121 : r4 12 ≠ 1 := stop 12
  have h122 : r4 13 ≠ 1 := stop 13
  have h123 : r4 14 = 0 := e4.2.2.2 14 0 rfl
  have h127 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h5
  have h134 : r0 7 ≠ 2 := exclude (e1.1 7) h43
  have h135 : r0 8 ≠ 0 := exclude (e1.1 8) h46
  have h136 : r0 9 ≠ 0 := exclude (e0.2.1 9 10 rfl) h19
  have h140 : r0 12 ≠ 0 := exclude (e0.2.1 12 13 rfl) h28
  have h145 : r1 1 ≠ 2 := exclude (e2.1 1) h58
  have h146 : r1 2 ≠ 2 := exclude (e1.2.1 2 3 rfl) h37
  have h153 : r1 6 ≠ 2 := exclude (e1.2.1 6 7 rfl) h43
  have h159 : r1 9 ≠ 2 := exclude (e1.2.1 9 10 rfl) h49
  have h164 : r1 12 ≠ 2 := exclude (e2.1 12) h74
  have h165 : r1 13 ≠ 2 := exclude (e1.2.1 13 14 rfl) h54
  have h172 : r2 2 ≠ 0 := exclude (e2.2.1 2 3 rfl) h61
  have h177 : r2 6 ≠ 0 := exclude (e2.2.1 6 7 rfl) h67
  have h178 : r2 6 ≠ 2 := exclude (e3.1 6) h89
  have h183 : r2 9 ≠ 0 := exclude (e2.2.1 9 10 rfl) h72
  have h190 : r2 13 ≠ 0 := exclude (e2.2.1 13 14 rfl) h77
  have h195 : r3 2 ≠ 2 := exclude (e3.2.1 2 3 rfl) h84
  have h200 : r3 5 ≠ 2 := exclude (e3.2.1 5 6 rfl) h89
  have h206 : r3 9 ≠ 2 := exclude (e4.1 9) h116
  have h207 : r3 10 ≠ 2 := exclude (e3.2.1 10 11 rfl) h95
  have h213 : r3 13 ≠ 2 := exclude (e3.2.1 13 14 rfl) h100
  have h217 : r4 5 ≠ 0 := exclude (e4.2.1 5 6 rfl) h111
  have h222 : r4 13 ≠ 0 := exclude (e4.2.1 13 14 rfl) h123
  have h224 : r0 1 = 3 := only3 (r0 1) h127 h4 h2
  have h225 : r1 1 ≠ 3 := exclude (Ne.symm (e1.1 1)) h224
  have h229 : r0 12 = 3 := only3 (r0 12) h140 h27 h25
  have h230 : r1 12 ≠ 3 := exclude (Ne.symm (e1.1 12)) h229
  have h232 : r1 1 = 1 := only1 (r1 1) h35 h145 h225
  have h233 : r1 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h232
  have h234 : r1 2 = 3 := only3 (r1 2) h8 h233 h146
  have h235 : r2 2 ≠ 3 := exclude (Ne.symm (e2.1 2)) h234
  have h236 : r1 12 = 1 := only1 (r1 12) h52 h164 h230
  have h237 : r1 13 ≠ 1 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h236
  have h238 : r1 13 = 3 := only3 (r1 13) h31 h237 h165
  have h239 : r2 13 ≠ 3 := exclude (Ne.symm (e2.1 13)) h238
  have h242 : r2 2 = 1 := only1 (r2 2) h172 h59 h235
  have h243 : r3 2 ≠ 1 := exclude (Ne.symm (e3.1 2)) h242
  have h244 : r2 13 = 1 := only1 (r2 13) h190 h75 h239
  have h245 : r3 13 ≠ 1 := exclude (Ne.symm (e3.1 13)) h244
  have h247 : r3 2 = 3 := only3 (r3 2) h82 h243 h195
  have h248 : r4 2 ≠ 3 := exclude (Ne.symm (e4.1 2)) h247
  have h249 : r3 13 = 3 := only3 (r3 13) h98 h245 h213
  have h250 : r4 13 ≠ 3 := exclude (Ne.symm (e4.1 13)) h249
  have h251 : r4 2 = 0 := only0 (r4 2) h107 h106 h248
  have h252 : r4 3 ≠ 0 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h251
  have h253 : r4 3 = 3 := only3 (r4 3) h252 h108 h85
  have h254 : r4 4 ≠ 3 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h253
  have h255 : r4 4 = 2 := only2 (r4 4) h88 h109 h254
  have h256 : r4 5 ≠ 2 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h255
  have h257 : r4 5 = 3 := only3 (r4 5) h217 h110 h256
  have h259 : r4 13 = 2 := only2 (r4 13) h222 h122 h250
  have h260 : r3 5 ≠ 3 := exclude (e4.1 5) h257
  have h262 : r4 12 ≠ 2 := exclude (e4.2.1 12 13 rfl) h259
  have h263 : r3 5 = 1 := only1 (r3 5) h87 h200 h260
  have h265 : r4 12 = 3 := only3 (r4 12) h99 h121 h262
  have h266 : r2 5 ≠ 1 := exclude (e3.1 5) h263
  have h267 : r4 11 ≠ 3 := exclude (e4.2.1 11 12 rfl) h265
  have h268 : r2 5 = 3 := only3 (r2 5) h42 h266 h65
  have h269 : r2 6 ≠ 3 := exclude (Ne.symm (e2.2.1 5 6 rfl)) h268
  have h270 : r2 6 = 1 := only1 (r2 6) h177 h178 h269
  have h271 : r4 11 = 0 := only0 (r4 11) h120 h96 h267
  have h272 : r1 6 ≠ 1 := exclude (e2.1 6) h270
  have h273 : r4 10 ≠ 0 := exclude (e4.2.1 10 11 rfl) h271
  have h274 : r1 6 = 3 := only3 (r1 6) h41 h272 h153
  have h275 : r4 10 = 3 := only3 (r4 10) h273 h119 h118
  have h276 : r0 6 ≠ 3 := exclude (e1.1 6) h274
  have h277 : r3 10 ≠ 3 := exclude (e4.1 10) h275
  have h278 : r0 6 = 0 := only0 (r0 6) h15 h13 h276
  have h279 : r0 7 ≠ 0 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h278
  have h280 : r0 7 = 3 := only3 (r0 7) h279 h16 h134
  have h281 : r0 8 ≠ 3 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h280
  have h282 : r0 8 = 2 := only2 (r0 8) h135 h17 h281
  have h283 : r0 9 ≠ 2 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h282
  have h284 : r0 9 = 3 := only3 (r0 9) h136 h18 h283
  have h285 : r1 9 ≠ 3 := exclude (Ne.symm (e1.1 9)) h284
  have h286 : r1 9 = 1 := only1 (r1 9) h47 h159 h285
  have h287 : r2 9 ≠ 1 := exclude (Ne.symm (e2.1 9)) h286
  have h288 : r2 9 = 3 := only3 (r2 9) h183 h287 h70
  have h289 : r3 9 ≠ 3 := exclude (Ne.symm (e3.1 9)) h288
  have h290 : r3 9 = 1 := only1 (r3 9) h93 h206 h289
  have h291 : r3 10 ≠ 1 := exclude (Ne.symm (e3.2.1 9 10 rfl)) h290
  exact empty (r3 10) h73 h291 h207 h277

theorem realized : attained 15 2 5 34 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4]) [0, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    exact Fixed.done

end w15b2h5

namespace w15b3h5

-- .13131313131313
def p0 : Pins 15 := pins 13962052416200
def f0 (i : Fin 15) : List Nat :=
  ([[],
    [572662316, 930576242, 143165572, 930576242, 572662316],
    [572662323, 930576238, 143165572, 930576242, 572662316],
    [572662499, 930576158, 143165572, 930576242, 572662316],
    [572662563, 930576094, 143165572, 930576242, 572662316],
    [572665379, 930574814, 143165572, 930576242, 572662316],
    [572666403, 930573790, 143165572, 930576242, 572662316],
    [572711459, 930553310, 143165572, 930576242, 572662316],
    [572727843, 930536926, 143165572, 930576242, 572662316],
    [573448739, 930209246, 143165572, 930576242, 572662316],
    [573710883, 929947102, 143165572, 930576242, 572662316],
    [585245219, 924704222, 143165572, 930576242, 572662316],
    [589439523, 920509918, 143165572, 930576242, 572662316],
    [773988899, 836623838, 143165572, 930576242, 572662316],
    [841097763, 769514974, 143165572, 930576242, 572662316]] : List (List Nat)).getD i.val []

-- 3XXXXXXXXXXXXXX
def p1 : Pins 15 := pins 3
def f1 (i : Fin 15) : List Nat :=
  ([[572662306, 930576248, 143165575, 930576242, 572662316],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- .2X313131313131
def p2 : Pins 15 := pins 6143303063056
def f2 (i : Fin 15) : List Nat :=
  ([[],
    [572662307, 930576198, 143165592, 930576242, 572662316],
    [],
    [572662307, 930576206, 143165668, 930576274, 572662316],
    [572662307, 930575438, 143165876, 930575570, 572662316],
    [572662307, 930576206, 143166644, 930576850, 572662316],
    [572662307, 930563918, 143169716, 930565586, 572662316],
    [572662307, 930576206, 143182004, 930586066, 572662316],
    [572662307, 930379598, 143231156, 930405842, 572662316],
    [572662307, 930576206, 143427764, 930733522, 572662316],
    [572662307, 927430478, 144214196, 927849938, 572662316],
    [572662307, 930576206, 147359924, 933092818, 572662316],
    [572662307, 880244558, 159942836, 886955474, 572662316],
    [572662307, 930576206, 210274484, 970841554, 572662316],
    [572662307, 125269838, 948471988, 232644050, 572662316]] : List (List Nat)).getD i.val []

-- 3XXXXXXXXXXXXXX
def p3 : Pins 15 := pins 3
def f3 (i : Fin 15) : List Nat :=
  ([[572662307, 930576206, 143165620, 930576203, 572662316],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 1X3131313131313
def p4 : Pins 15 := pins 13962052416193
def f4 (i : Fin 15) : List Nat :=
  ([[572662307, 930576206, 143165620, 930576206, 572662307],
    [],
    [572662307, 930576206, 143165620, 930576226, 572662328],
    [572662307, 930576206, 143165620, 930576146, 572662508],
    [572662307, 930576206, 143165620, 930576082, 572662572],
    [572662307, 930576206, 143165620, 930574802, 572665388],
    [572662307, 930576206, 143165620, 930573778, 572666412],
    [572662307, 930576206, 143165620, 930553298, 572711468],
    [572662307, 930576206, 143165620, 930536914, 572727852],
    [572662307, 930576206, 143165620, 930209234, 573448748],
    [572662307, 930576206, 143165620, 929947090, 573710892],
    [572662307, 930576206, 143165620, 924704210, 585245228],
    [572662307, 930576206, 143165620, 920509906, 589439532],
    [572662307, 930576206, 143165620, 836623826, 773988908],
    [572662307, 930576206, 143165620, 769514962, 841097772]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 15 3).can [p0, p1, p2, p3, p4] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, last⟩, stop⟩
  change r4 = w at last
  subst w
  have h1 : r0 1 = 0 := e0.2.2.2 1 0 rfl
  have h4 : r1 1 ≠ 0 := exclude (Ne.symm (e1.1 1)) h1
  have h5 : r0 2 = 2 := e0.2.2.2 2 2 rfl
  have h8 : r1 2 ≠ 2 := exclude (Ne.symm (e1.1 2)) h5
  have h9 : r0 3 = 0 := e0.2.2.2 3 0 rfl
  have h12 : r1 3 ≠ 0 := exclude (Ne.symm (e1.1 3)) h9
  have h13 : r0 4 = 2 := e0.2.2.2 4 2 rfl
  have h16 : r1 4 ≠ 2 := exclude (Ne.symm (e1.1 4)) h13
  have h17 : r0 5 = 0 := e0.2.2.2 5 0 rfl
  have h20 : r1 5 ≠ 0 := exclude (Ne.symm (e1.1 5)) h17
  have h21 : r0 6 = 2 := e0.2.2.2 6 2 rfl
  have h24 : r1 6 ≠ 2 := exclude (Ne.symm (e1.1 6)) h21
  have h25 : r0 7 = 0 := e0.2.2.2 7 0 rfl
  have h28 : r1 7 ≠ 0 := exclude (Ne.symm (e1.1 7)) h25
  have h29 : r0 8 = 2 := e0.2.2.2 8 2 rfl
  have h32 : r1 8 ≠ 2 := exclude (Ne.symm (e1.1 8)) h29
  have h33 : r0 9 = 0 := e0.2.2.2 9 0 rfl
  have h36 : r1 9 ≠ 0 := exclude (Ne.symm (e1.1 9)) h33
  have h37 : r0 10 = 2 := e0.2.2.2 10 2 rfl
  have h40 : r1 10 ≠ 2 := exclude (Ne.symm (e1.1 10)) h37
  have h41 : r0 11 = 0 := e0.2.2.2 11 0 rfl
  have h44 : r1 11 ≠ 0 := exclude (Ne.symm (e1.1 11)) h41
  have h45 : r0 12 = 2 := e0.2.2.2 12 2 rfl
  have h48 : r1 12 ≠ 2 := exclude (Ne.symm (e1.1 12)) h45
  have h49 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h52 : r1 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h49
  have h53 : r0 14 = 2 := e0.2.2.2 14 2 rfl
  have h55 : r1 14 ≠ 2 := exclude (Ne.symm (e1.1 14)) h53
  have h56 : r1 0 = 2 := e1.2.2.2 0 2 rfl
  have h58 : r1 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h56
  have h60 : r1 14 ≠ 1 := e1.2.2.1 14 (by decide)
  have h62 : r2 1 = 1 := e2.2.2.2 1 1 rfl
  have h63 : r2 2 ≠ 1 := exclude (Ne.symm (e2.2.1 1 2 rfl)) h62
  have h64 : r3 1 ≠ 1 := exclude (Ne.symm (e3.1 1)) h62
  have h65 : r2 3 = 2 := e2.2.2.2 3 2 rfl
  have h67 : r3 3 ≠ 2 := exclude (Ne.symm (e3.1 3)) h65
  have h68 : r2 4 = 0 := e2.2.2.2 4 0 rfl
  have h70 : r3 4 ≠ 0 := exclude (Ne.symm (e3.1 4)) h68
  have h71 : r2 5 = 2 := e2.2.2.2 5 2 rfl
  have h73 : r3 5 ≠ 2 := exclude (Ne.symm (e3.1 5)) h71
  have h74 : r2 6 = 0 := e2.2.2.2 6 0 rfl
  have h76 : r3 6 ≠ 0 := exclude (Ne.symm (e3.1 6)) h74
  have h77 : r2 7 = 2 := e2.2.2.2 7 2 rfl
  have h79 : r3 7 ≠ 2 := exclude (Ne.symm (e3.1 7)) h77
  have h80 : r2 8 = 0 := e2.2.2.2 8 0 rfl
  have h82 : r3 8 ≠ 0 := exclude (Ne.symm (e3.1 8)) h80
  have h83 : r2 9 = 2 := e2.2.2.2 9 2 rfl
  have h85 : r3 9 ≠ 2 := exclude (Ne.symm (e3.1 9)) h83
  have h86 : r2 10 = 0 := e2.2.2.2 10 0 rfl
  have h88 : r3 10 ≠ 0 := exclude (Ne.symm (e3.1 10)) h86
  have h89 : r2 11 = 2 := e2.2.2.2 11 2 rfl
  have h91 : r3 11 ≠ 2 := exclude (Ne.symm (e3.1 11)) h89
  have h92 : r2 12 = 0 := e2.2.2.2 12 0 rfl
  have h94 : r3 12 ≠ 0 := exclude (Ne.symm (e3.1 12)) h92
  have h95 : r2 13 = 2 := e2.2.2.2 13 2 rfl
  have h97 : r3 13 ≠ 2 := exclude (Ne.symm (e3.1 13)) h95
  have h98 : r2 14 = 0 := e2.2.2.2 14 0 rfl
  have h100 : r3 14 ≠ 0 := exclude (Ne.symm (e3.1 14)) h98
  have h101 : r3 0 = 2 := e3.2.2.2 0 2 rfl
  have h103 : r3 1 ≠ 2 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h101
  have h105 : r3 14 ≠ 1 := e3.2.2.1 14 (by decide)
  have h106 : r4 0 = 0 := e4.2.2.2 0 0 rfl
  have h108 : r4 1 ≠ 0 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h106
  have h109 : r4 1 ≠ 1 := stop 1
  have h110 : r4 2 = 2 := e4.2.2.2 2 2 rfl
  have h113 : r4 3 = 0 := e4.2.2.2 3 0 rfl
  have h116 : r4 4 = 2 := e4.2.2.2 4 2 rfl
  have h119 : r4 5 = 0 := e4.2.2.2 5 0 rfl
  have h122 : r4 6 = 2 := e4.2.2.2 6 2 rfl
  have h125 : r4 7 = 0 := e4.2.2.2 7 0 rfl
  have h128 : r4 8 = 2 := e4.2.2.2 8 2 rfl
  have h131 : r4 9 = 0 := e4.2.2.2 9 0 rfl
  have h134 : r4 10 = 2 := e4.2.2.2 10 2 rfl
  have h137 : r4 11 = 0 := e4.2.2.2 11 0 rfl
  have h140 : r4 12 = 2 := e4.2.2.2 12 2 rfl
  have h143 : r4 13 = 0 := e4.2.2.2 13 0 rfl
  have h146 : r4 14 = 2 := e4.2.2.2 14 2 rfl
  have h167 : r1 1 ≠ 1 := exclude (e2.1 1) h62
  have h168 : r1 3 ≠ 2 := exclude (e2.1 3) h65
  have h169 : r1 4 ≠ 0 := exclude (e2.1 4) h68
  have h170 : r1 5 ≠ 2 := exclude (e2.1 5) h71
  have h171 : r1 6 ≠ 0 := exclude (e2.1 6) h74
  have h172 : r1 7 ≠ 2 := exclude (e2.1 7) h77
  have h173 : r1 8 ≠ 0 := exclude (e2.1 8) h80
  have h174 : r1 9 ≠ 2 := exclude (e2.1 9) h83
  have h175 : r1 10 ≠ 0 := exclude (e2.1 10) h86
  have h176 : r1 11 ≠ 2 := exclude (e2.1 11) h89
  have h177 : r1 12 ≠ 0 := exclude (e2.1 12) h92
  have h178 : r1 13 ≠ 2 := exclude (e2.1 13) h95
  have h179 : r1 14 ≠ 0 := exclude (e2.1 14) h98
  have h183 : r2 2 ≠ 2 := exclude (e2.2.1 2 3 rfl) h65
  have h210 : r3 2 ≠ 2 := exclude (e4.1 2) h110
  have h211 : r3 3 ≠ 0 := exclude (e4.1 3) h113
  have h212 : r3 4 ≠ 2 := exclude (e4.1 4) h116
  have h213 : r3 5 ≠ 0 := exclude (e4.1 5) h119
  have h214 : r3 6 ≠ 2 := exclude (e4.1 6) h122
  have h215 : r3 7 ≠ 0 := exclude (e4.1 7) h125
  have h216 : r3 8 ≠ 2 := exclude (e4.1 8) h128
  have h217 : r3 9 ≠ 0 := exclude (e4.1 9) h131
  have h218 : r3 10 ≠ 2 := exclude (e4.1 10) h134
  have h219 : r3 11 ≠ 0 := exclude (e4.1 11) h137
  have h220 : r3 12 ≠ 2 := exclude (e4.1 12) h140
  have h221 : r3 13 ≠ 0 := exclude (e4.1 13) h143
  have h222 : r3 14 ≠ 2 := exclude (e4.1 14) h146
  have h224 : r4 1 ≠ 2 := exclude (e4.2.1 1 2 rfl) h110
  have h240 : r1 1 = 3 := only3 (r1 1) h4 h167 h58
  have h241 : r1 2 ≠ 3 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h240
  have h242 : r1 14 = 3 := only3 (r1 14) h179 h60 h55
  have h243 : r3 14 = 3 := only3 (r3 14) h100 h105 h222
  have h244 : r4 1 = 3 := only3 (r4 1) h108 h109 h224
  have h245 : r1 13 ≠ 3 := exclude (e1.2.1 13 14 rfl) h242
  have h246 : r3 1 ≠ 3 := exclude (e4.1 1) h244
  have h247 : r3 13 ≠ 3 := exclude (e3.2.1 13 14 rfl) h243
  have h248 : r1 13 = 1 := only1 (r1 13) h52 h178 h245
  have h249 : r3 1 = 0 := only0 (r3 1) h64 h103 h246
  have h250 : r3 2 ≠ 0 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h249
  have h251 : r3 13 = 1 := only1 (r3 13) h221 h97 h247
  have h252 : r1 12 ≠ 1 := exclude (e1.2.1 12 13 rfl) h248
  have h253 : r3 12 ≠ 1 := exclude (e3.2.1 12 13 rfl) h251
  have h254 : r1 12 = 3 := only3 (r1 12) h177 h252 h48
  have h255 : r3 12 = 3 := only3 (r3 12) h94 h253 h220
  have h256 : r1 11 ≠ 3 := exclude (e1.2.1 11 12 rfl) h254
  have h257 : r3 11 ≠ 3 := exclude (e3.2.1 11 12 rfl) h255
  have h258 : r1 11 = 1 := only1 (r1 11) h44 h176 h256
  have h259 : r3 11 = 1 := only1 (r3 11) h219 h91 h257
  have h260 : r1 10 ≠ 1 := exclude (e1.2.1 10 11 rfl) h258
  have h261 : r3 10 ≠ 1 := exclude (e3.2.1 10 11 rfl) h259
  have h262 : r1 10 = 3 := only3 (r1 10) h175 h260 h40
  have h263 : r3 10 = 3 := only3 (r3 10) h88 h261 h218
  have h264 : r1 9 ≠ 3 := exclude (e1.2.1 9 10 rfl) h262
  have h265 : r3 9 ≠ 3 := exclude (e3.2.1 9 10 rfl) h263
  have h266 : r1 9 = 1 := only1 (r1 9) h36 h174 h264
  have h267 : r3 9 = 1 := only1 (r3 9) h217 h85 h265
  have h268 : r1 8 ≠ 1 := exclude (e1.2.1 8 9 rfl) h266
  have h269 : r3 8 ≠ 1 := exclude (e3.2.1 8 9 rfl) h267
  have h270 : r1 8 = 3 := only3 (r1 8) h173 h268 h32
  have h271 : r3 8 = 3 := only3 (r3 8) h82 h269 h216
  have h272 : r1 7 ≠ 3 := exclude (e1.2.1 7 8 rfl) h270
  have h273 : r3 7 ≠ 3 := exclude (e3.2.1 7 8 rfl) h271
  have h274 : r1 7 = 1 := only1 (r1 7) h28 h172 h272
  have h275 : r3 7 = 1 := only1 (r3 7) h215 h79 h273
  have h276 : r1 6 ≠ 1 := exclude (e1.2.1 6 7 rfl) h274
  have h277 : r3 6 ≠ 1 := exclude (e3.2.1 6 7 rfl) h275
  have h278 : r1 6 = 3 := only3 (r1 6) h171 h276 h24
  have h279 : r3 6 = 3 := only3 (r3 6) h76 h277 h214
  have h280 : r1 5 ≠ 3 := exclude (e1.2.1 5 6 rfl) h278
  have h281 : r3 5 ≠ 3 := exclude (e3.2.1 5 6 rfl) h279
  have h282 : r1 5 = 1 := only1 (r1 5) h20 h170 h280
  have h283 : r3 5 = 1 := only1 (r3 5) h213 h73 h281
  have h284 : r1 4 ≠ 1 := exclude (e1.2.1 4 5 rfl) h282
  have h285 : r3 4 ≠ 1 := exclude (e3.2.1 4 5 rfl) h283
  have h286 : r1 4 = 3 := only3 (r1 4) h169 h284 h16
  have h287 : r3 4 = 3 := only3 (r3 4) h70 h285 h212
  have h288 : r1 3 ≠ 3 := exclude (e1.2.1 3 4 rfl) h286
  have h289 : r3 3 ≠ 3 := exclude (e3.2.1 3 4 rfl) h287
  have h290 : r1 3 = 1 := only1 (r1 3) h12 h168 h288
  have h291 : r3 3 = 1 := only1 (r3 3) h211 h67 h289
  have h292 : r1 2 ≠ 1 := exclude (e1.2.1 2 3 rfl) h290
  have h293 : r3 2 ≠ 1 := exclude (e3.2.1 2 3 rfl) h291
  have h294 : r1 2 = 0 := only0 (r1 2) h292 h8 h241
  have h295 : r2 2 ≠ 0 := exclude (Ne.symm (e2.1 2)) h294
  have h296 : r2 2 = 3 := only3 (r2 2) h295 h63 h183
  have h297 : r3 2 ≠ 3 := exclude (Ne.symm (e3.1 2)) h296
  exact empty (r3 2) h250 h293 h210 h297

theorem realized : attained 15 3 5 43 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4]) [0, 1, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    exact Fixed.done

end w15b3h5

namespace w18b2h5

-- 3X13X1..3XXXX13X1.
def p0 : Pins 18 := pins 295218922423875
def f0 (i : Fin 18) : List Nat :=
  ([[55344771979, 48505318700, 6736938566, 47900732572, 12060904251],
    [],
    [55344772018, 48505318700, 6736938566, 47900732572, 12060904251],
    [55344771790, 48505317156, 6736940622, 47900730548, 12060905163],
    [],
    [55344810126, 48505315620, 6736940622, 47900730548, 12060905163],
    [],
    [],
    [55344575374, 48505842980, 6736545358, 47900601524, 12060963531],
    [],
    [],
    [],
    [],
    [55510709134, 48505842980, 6736545358, 47900601524, 12060963531],
    [54554407822, 42029837604, 15360034382, 39411330228, 15886168779],
    [],
    [9188815758, 35587386660, 15360034382, 39411330228, 15886168779],
    []] : List (List Nat)).getD i.val []

-- 1X31XX3.1X31X31XX3
def p1 : Pins 18 := pins 6761458583732929
def f1 (i : Fin 18) : List Nat :=
  ([[55344771982, 48505318691, 6736938566, 47900732572, 12060904251],
    [],
    [55344771982, 48505318680, 6736938566, 47900732572, 12060904251],
    [55344771982, 48505316452, 6736940750, 47900730548, 12060905163],
    [],
    [],
    [55344767886, 48505346340, 6736940622, 47900730548, 12060905163],
    [],
    [55344771982, 48505253156, 6736348750, 47900601524, 12060963531],
    [],
    [55346082702, 48504532260, 6736545358, 47900601524, 12060963531],
    [55334548366, 48459705636, 6736545358, 47900601524, 12060963531],
    [],
    [55359714190, 48421956900, 6736545358, 47900601524, 12060963531],
    [55359714190, 39077047588, 15896905294, 39411330228, 15886168779],
    [],
    [],
    [38179845006, 61357190436, 15360034382, 39411330228, 15886168779]] : List (List Nat)).getD i.val []

-- 3X1.3X13XX13X1.3X1
def p2 : Pins 18 := pins 2357929535877187
def f2 (i : Fin 18) : List Nat :=
  ([[55344771982, 48505318692, 6736938571, 47900732572, 12060904251],
    [],
    [55344771982, 48505318692, 6736938706, 47900732548, 12060904251],
    [],
    [55344771982, 48505318692, 6736939854, 47900730548, 12060905163],
    [],
    [55344771982, 48505318692, 6736941646, 47900730548, 12060905163],
    [55344771982, 48505318692, 6737020494, 47900601524, 12060963531],
    [],
    [],
    [55344771982, 48505318692, 6737331790, 47902698676, 12060963531],
    [55359714190, 48472288548, 6749128270, 47900601524, 12060963531],
    [],
    [55359714190, 48472288548, 7323747918, 47799938228, 12060963531],
    [],
    [55359714190, 48472288548, 12138808910, 39411330228, 15886168779],
    [],
    [55359714190, 48472288548, 54014740046, 39411330228, 15886168779]] : List (List Nat)).getD i.val []

-- 1XX31X31X3.1XX31X3
def p3 : Pins 18 := pins 6803786948154881
def f3 (i : Fin 18) : List Nat :=
  ([[55344771982, 48505318692, 6736938574, 47900732563, 12060904248],
    [],
    [],
    [55344771982, 48505318692, 6736938574, 47900732644, 12060904331],
    [55344771982, 48505318692, 6736938574, 47900729780, 12060903627],
    [],
    [55344771982, 48505318692, 6736938574, 47900727476, 12060910283],
    [55344771982, 48505318692, 6736938574, 47900552372, 12060865227],
    [],
    [55344771982, 48505318692, 6736676430, 47902502068, 12060963531],
    [],
    [55359714190, 48472288548, 6770099790, 47862852788, 12048380619],
    [],
    [],
    [55359714190, 48472288548, 6770099790, 48202591412, 12396507851],
    [55359714190, 48472288548, 6770099790, 36190104756, 9443717835],
    [],
    [55359714190, 48472288548, 6770099790, 60886166708, 15886168779]] : List (List Nat)).getD i.val []

-- .3XXXXXXX1..3XXXX1
def p4 : Pins 18 := pins 2252006106333208
def f4 (i : Fin 18) : List Nat :=
  ([[],
    [55344771982, 48505318692, 6736938574, 47900732596, 12060904226],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [55344771982, 48505318692, 6736938574, 47900732596, 12059456203],
    [],
    [],
    [55359714190, 48472288548, 6770099790, 48001264820, 11960300235],
    [],
    [],
    [],
    [],
    [55359714190, 48472288548, 6770099790, 48001264820, 54540874443]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 18 2).can [p0, p1, p2, p3, p4] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, last⟩, stop⟩
  change r4 = w at last
  subst w
  have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
  have h2 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
  have h4 : r0 1 ≠ 1 := (init 1) ▸ Ne.symm (e0.1 1)
  have h5 : r0 2 = 0 := e0.2.2.2 2 0 rfl
  have h9 : r0 3 = 2 := e0.2.2.2 3 2 rfl
  have h11 : r0 4 ≠ 2 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h9
  have h13 : r0 4 ≠ 1 := (init 4) ▸ Ne.symm (e0.1 4)
  have h14 : r0 5 = 0 := e0.2.2.2 5 0 rfl
  have h17 : r1 5 ≠ 0 := exclude (Ne.symm (e1.1 5)) h14
  have h20 : r0 8 = 2 := e0.2.2.2 8 2 rfl
  have h22 : r0 9 ≠ 2 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h20
  have h24 : r0 9 ≠ 1 := (init 9) ▸ Ne.symm (e0.1 9)
  have h25 : r0 10 ≠ 1 := (init 10) ▸ Ne.symm (e0.1 10)
  have h26 : r0 11 ≠ 1 := (init 11) ▸ Ne.symm (e0.1 11)
  have h27 : r0 12 ≠ 1 := (init 12) ▸ Ne.symm (e0.1 12)
  have h28 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h32 : r0 14 = 2 := e0.2.2.2 14 2 rfl
  have h34 : r0 15 ≠ 2 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h32
  have h36 : r0 15 ≠ 1 := (init 15) ▸ Ne.symm (e0.1 15)
  have h37 : r0 16 = 0 := e0.2.2.2 16 0 rfl
  have h40 : r1 16 ≠ 0 := exclude (Ne.symm (e1.1 16)) h37
  have h42 : r1 0 = 0 := e1.2.2.2 0 0 rfl
  have h44 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h42
  have h46 : r1 2 = 2 := e1.2.2.2 2 2 rfl
  have h48 : r1 3 = 0 := e1.2.2.2 3 0 rfl
  have h49 : r1 4 ≠ 0 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h48
  have h51 : r1 6 = 2 := e1.2.2.2 6 2 rfl
  have h54 : r1 8 = 0 := e1.2.2.2 8 0 rfl
  have h55 : r1 9 ≠ 0 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h54
  have h56 : r2 8 ≠ 0 := exclude (Ne.symm (e2.1 8)) h54
  have h57 : r1 10 = 2 := e1.2.2.2 10 2 rfl
  have h60 : r1 11 = 0 := e1.2.2.2 11 0 rfl
  have h61 : r1 12 ≠ 0 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h60
  have h63 : r1 13 = 2 := e1.2.2.2 13 2 rfl
  have h65 : r1 14 = 0 := e1.2.2.2 14 0 rfl
  have h66 : r1 15 ≠ 0 := exclude (Ne.symm (e1.2.1 14 15 rfl)) h65
  have h68 : r1 17 = 2 := e1.2.2.2 17 2 rfl
  have h71 : r2 0 = 2 := e2.2.2.2 0 2 rfl
  have h73 : r2 1 ≠ 2 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h71
  have h75 : r2 2 = 0 := e2.2.2.2 2 0 rfl
  have h76 : r3 2 ≠ 0 := exclude (Ne.symm (e3.1 2)) h75
  have h77 : r2 4 = 2 := e2.2.2.2 4 2 rfl
  have h78 : r2 5 ≠ 2 := exclude (Ne.symm (e2.2.1 4 5 rfl)) h77
  have h80 : r2 6 = 0 := e2.2.2.2 6 0 rfl
  have h83 : r2 7 = 2 := e2.2.2.2 7 2 rfl
  have h84 : r2 8 ≠ 2 := exclude (Ne.symm (e2.2.1 7 8 rfl)) h83
  have h86 : r2 10 = 0 := e2.2.2.2 10 0 rfl
  have h88 : r2 11 = 2 := e2.2.2.2 11 2 rfl
  have h89 : r2 12 ≠ 2 := exclude (Ne.symm (e2.2.1 11 12 rfl)) h88
  have h91 : r2 13 = 0 := e2.2.2.2 13 0 rfl
  have h92 : r3 13 ≠ 0 := exclude (Ne.symm (e3.1 13)) h91
  have h93 : r2 15 = 2 := e2.2.2.2 15 2 rfl
  have h94 : r2 16 ≠ 2 := exclude (Ne.symm (e2.2.1 15 16 rfl)) h93
  have h96 : r2 17 = 0 := e2.2.2.2 17 0 rfl
  have h99 : r3 0 = 0 := e3.2.2.2 0 0 rfl
  have h101 : r3 1 ≠ 0 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h99
  have h103 : r3 3 = 2 := e3.2.2.2 3 2 rfl
  have h104 : r4 3 ≠ 2 := exclude (Ne.symm (e4.1 3)) h103
  have h105 : r3 4 = 0 := e3.2.2.2 4 0 rfl
  have h106 : r3 5 ≠ 0 := exclude (Ne.symm (e3.2.1 4 5 rfl)) h105
  have h107 : r4 4 ≠ 0 := exclude (Ne.symm (e4.1 4)) h105
  have h108 : r3 6 = 2 := e3.2.2.2 6 2 rfl
  have h109 : r4 6 ≠ 2 := exclude (Ne.symm (e4.1 6)) h108
  have h110 : r3 7 = 0 := e3.2.2.2 7 0 rfl
  have h111 : r3 8 ≠ 0 := exclude (Ne.symm (e3.2.1 7 8 rfl)) h110
  have h112 : r4 7 ≠ 0 := exclude (Ne.symm (e4.1 7)) h110
  have h113 : r3 9 = 2 := e3.2.2.2 9 2 rfl
  have h116 : r3 11 = 0 := e3.2.2.2 11 0 rfl
  have h117 : r3 12 ≠ 0 := exclude (Ne.symm (e3.2.1 11 12 rfl)) h116
  have h119 : r3 14 = 2 := e3.2.2.2 14 2 rfl
  have h120 : r4 14 ≠ 2 := exclude (Ne.symm (e4.1 14)) h119
  have h121 : r3 15 = 0 := e3.2.2.2 15 0 rfl
  have h122 : r3 16 ≠ 0 := exclude (Ne.symm (e3.2.1 15 16 rfl)) h121
  have h123 : r4 15 ≠ 0 := exclude (Ne.symm (e4.1 15)) h121
  have h124 : r3 17 = 2 := e3.2.2.2 17 2 rfl
  have h128 : r4 1 = 2 := e4.2.2.2 1 2 rfl
  have h130 : r4 2 ≠ 2 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h128
  have h131 : r4 2 ≠ 1 := stop 2
  have h132 : r4 3 ≠ 1 := stop 3
  have h133 : r4 4 ≠ 1 := stop 4
  have h134 : r4 5 ≠ 1 := stop 5
  have h135 : r4 6 ≠ 1 := stop 6
  have h136 : r4 7 ≠ 1 := stop 7
  have h137 : r4 8 ≠ 1 := stop 8
  have h138 : r4 9 = 0 := e4.2.2.2 9 0 rfl
  have h143 : r4 12 = 2 := e4.2.2.2 12 2 rfl
  have h145 : r4 13 ≠ 2 := exclude (Ne.symm (e4.2.1 12 13 rfl)) h143
  have h146 : r4 13 ≠ 1 := stop 13
  have h147 : r4 14 ≠ 1 := stop 14
  have h148 : r4 15 ≠ 1 := stop 15
  have h149 : r4 16 ≠ 1 := stop 16
  have h150 : r4 17 = 0 := e4.2.2.2 17 0 rfl
  have h154 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h5
  have h158 : r0 4 ≠ 0 := exclude (e0.2.1 4 5 rfl) h14
  have h165 : r0 10 ≠ 2 := exclude (e1.1 10) h57
  have h166 : r0 11 ≠ 0 := exclude (e1.1 11) h60
  have h167 : r0 12 ≠ 0 := exclude (e0.2.1 12 13 rfl) h28
  have h171 : r0 15 ≠ 0 := exclude (e0.2.1 15 16 rfl) h37
  have h176 : r1 1 ≠ 2 := exclude (e1.2.1 1 2 rfl) h46
  have h181 : r1 4 ≠ 2 := exclude (e2.1 4) h77
  have h182 : r1 5 ≠ 2 := exclude (e1.2.1 5 6 rfl) h51
  have h189 : r1 9 ≠ 2 := exclude (e1.2.1 9 10 rfl) h57
  have h195 : r1 12 ≠ 2 := exclude (e1.2.1 12 13 rfl) h63
  have h200 : r1 15 ≠ 2 := exclude (e2.1 15) h93
  have h201 : r1 16 ≠ 2 := exclude (e1.2.1 16 17 rfl) h68
  have h205 : r2 1 ≠ 0 := exclude (e2.2.1 1 2 rfl) h75
  have h212 : r2 5 ≠ 0 := exclude (e2.2.1 5 6 rfl) h80
  have h217 : r2 9 ≠ 0 := exclude (e2.2.1 9 10 rfl) h86
  have h218 : r2 9 ≠ 2 := exclude (e3.1 9) h113
  have h223 : r2 12 ≠ 0 := exclude (e2.2.1 12 13 rfl) h91
  have h230 : r2 16 ≠ 0 := exclude (e2.2.1 16 17 rfl) h96
  have h233 : r3 1 ≠ 2 := exclude (e4.1 1) h128
  have h234 : r3 2 ≠ 2 := exclude (e3.2.1 2 3 rfl) h103
  have h240 : r3 5 ≠ 2 := exclude (e3.2.1 5 6 rfl) h108
  have h245 : r3 8 ≠ 2 := exclude (e3.2.1 8 9 rfl) h113
  have h251 : r3 12 ≠ 2 := exclude (e4.1 12) h143
  have h252 : r3 13 ≠ 2 := exclude (e3.2.1 13 14 rfl) h119
  have h258 : r3 16 ≠ 2 := exclude (e3.2.1 16 17 rfl) h124
  have h263 : r4 8 ≠ 0 := exclude (e4.2.1 8 9 rfl) h138
  have h268 : r4 16 ≠ 0 := exclude (e4.2.1 16 17 rfl) h150
  have h270 : r0 1 = 3 := only3 (r0 1) h154 h4 h2
  have h271 : r1 1 ≠ 3 := exclude (Ne.symm (e1.1 1)) h270
  have h272 : r0 4 = 3 := only3 (r0 4) h158 h13 h11
  have h273 : r1 4 ≠ 3 := exclude (Ne.symm (e1.1 4)) h272
  have h277 : r0 15 = 3 := only3 (r0 15) h171 h36 h34
  have h278 : r1 15 ≠ 3 := exclude (Ne.symm (e1.1 15)) h277
  have h280 : r1 1 = 1 := only1 (r1 1) h44 h176 h271
  have h281 : r2 1 ≠ 1 := exclude (Ne.symm (e2.1 1)) h280
  have h282 : r1 4 = 1 := only1 (r1 4) h49 h181 h273
  have h283 : r1 5 ≠ 1 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h282
  have h284 : r1 5 = 3 := only3 (r1 5) h17 h283 h182
  have h285 : r2 5 ≠ 3 := exclude (Ne.symm (e2.1 5)) h284
  have h286 : r1 15 = 1 := only1 (r1 15) h66 h200 h278
  have h287 : r1 16 ≠ 1 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h286
  have h288 : r1 16 = 3 := only3 (r1 16) h40 h287 h201
  have h289 : r2 16 ≠ 3 := exclude (Ne.symm (e2.1 16)) h288
  have h290 : r2 1 = 3 := only3 (r2 1) h205 h281 h73
  have h291 : r3 1 ≠ 3 := exclude (Ne.symm (e3.1 1)) h290
  have h292 : r2 5 = 1 := only1 (r2 5) h212 h78 h285
  have h293 : r3 5 ≠ 1 := exclude (Ne.symm (e3.1 5)) h292
  have h294 : r2 16 = 1 := only1 (r2 16) h230 h94 h289
  have h295 : r3 16 ≠ 1 := exclude (Ne.symm (e3.1 16)) h294
  have h296 : r3 1 = 1 := only1 (r3 1) h101 h233 h291
  have h297 : r3 2 ≠ 1 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h296
  have h298 : r3 2 = 3 := only3 (r3 2) h76 h297 h234
  have h299 : r4 2 ≠ 3 := exclude (Ne.symm (e4.1 2)) h298
  have h300 : r3 5 = 3 := only3 (r3 5) h106 h293 h240
  have h301 : r4 5 ≠ 3 := exclude (Ne.symm (e4.1 5)) h300
  have h302 : r3 16 = 3 := only3 (r3 16) h122 h295 h258
  have h303 : r4 16 ≠ 3 := exclude (Ne.symm (e4.1 16)) h302
  have h305 : r4 2 = 0 := only0 (r4 2) h131 h130 h299
  have h306 : r4 3 ≠ 0 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h305
  have h307 : r4 3 = 3 := only3 (r4 3) h306 h132 h104
  have h308 : r4 4 ≠ 3 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h307
  have h309 : r4 4 = 2 := only2 (r4 4) h107 h133 h308
  have h310 : r4 5 ≠ 2 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h309
  have h311 : r4 5 = 0 := only0 (r4 5) h134 h310 h301
  have h312 : r4 6 ≠ 0 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h311
  have h313 : r4 6 = 3 := only3 (r4 6) h312 h135 h109
  have h314 : r4 7 ≠ 3 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h313
  have h315 : r4 7 = 2 := only2 (r4 7) h112 h136 h314
  have h316 : r4 8 ≠ 2 := exclude (Ne.symm (e4.2.1 7 8 rfl)) h315
  have h317 : r4 8 = 3 := only3 (r4 8) h263 h137 h316
  have h319 : r4 16 = 2 := only2 (r4 16) h268 h149 h303
  have h320 : r3 8 ≠ 3 := exclude (e4.1 8) h317
  have h322 : r4 15 ≠ 2 := exclude (e4.2.1 15 16 rfl) h319
  have h323 : r3 8 = 1 := only1 (r3 8) h111 h245 h320
  have h325 : r4 15 = 3 := only3 (r4 15) h123 h148 h322
  have h326 : r2 8 ≠ 1 := exclude (e3.1 8) h323
  have h327 : r4 14 ≠ 3 := exclude (e4.2.1 14 15 rfl) h325
  have h328 : r2 8 = 3 := only3 (r2 8) h56 h326 h84
  have h329 : r2 9 ≠ 3 := exclude (Ne.symm (e2.2.1 8 9 rfl)) h328
  have h330 : r2 9 = 1 := only1 (r2 9) h217 h218 h329
  have h331 : r4 14 = 0 := only0 (r4 14) h147 h120 h327
  have h332 : r1 9 ≠ 1 := exclude (e2.1 9) h330
  have h333 : r4 13 ≠ 0 := exclude (e4.2.1 13 14 rfl) h331
  have h334 : r1 9 = 3 := only3 (r1 9) h55 h332 h189
  have h335 : r4 13 = 3 := only3 (r4 13) h333 h146 h145
  have h336 : r0 9 ≠ 3 := exclude (e1.1 9) h334
  have h337 : r3 13 ≠ 3 := exclude (e4.1 13) h335
  have h338 : r0 9 = 0 := only0 (r0 9) h24 h22 h336
  have h339 : r0 10 ≠ 0 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h338
  have h340 : r0 10 = 3 := only3 (r0 10) h339 h25 h165
  have h341 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h340
  have h342 : r0 11 = 2 := only2 (r0 11) h166 h26 h341
  have h343 : r0 12 ≠ 2 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h342
  have h344 : r0 12 = 3 := only3 (r0 12) h167 h27 h343
  have h345 : r1 12 ≠ 3 := exclude (Ne.symm (e1.1 12)) h344
  have h346 : r1 12 = 1 := only1 (r1 12) h61 h195 h345
  have h347 : r2 12 ≠ 1 := exclude (Ne.symm (e2.1 12)) h346
  have h348 : r2 12 = 3 := only3 (r2 12) h223 h347 h89
  have h349 : r3 12 ≠ 3 := exclude (Ne.symm (e3.1 12)) h348
  have h350 : r3 12 = 1 := only1 (r3 12) h117 h251 h349
  have h351 : r3 13 ≠ 1 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h350
  exact empty (r3 13) h92 h351 h252 h337

theorem realized : attained 18 2 5 42 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4]) [0, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    exact Fixed.done

end w18b2h5

namespace w18b3h5

-- 343434343434343X14
def p0 : Pins 18 := pins 9304311730157795
def f0 (i : Fin 18) : List Nat :=
  ([[55548243692, 38941036818, 16034544571, 35505062980, 64138178286],
    [55548243682, 38941036828, 16034544571, 35505062980, 64138178286],
    [55548243662, 38941036836, 16034544571, 35505062980, 64138178286],
    [55548243502, 38941036996, 16034544571, 35505062980, 64138178286],
    [55548243182, 38941037124, 16034544571, 35505062980, 64138178286],
    [55548240622, 38941039684, 16034544571, 35505062980, 64138178286],
    [55548235502, 38941041732, 16034544571, 35505062980, 64138178286],
    [55548194542, 38941082692, 16034544571, 35505062980, 64138178286],
    [55548112622, 38941115460, 16034544571, 35505062980, 64138178286],
    [55547457262, 38941770820, 16034544571, 35505062980, 64138178286],
    [55546146542, 38942295108, 16034544571, 35505062980, 64138178286],
    [55535660782, 38952780868, 16034544571, 35505062980, 64138178286],
    [55514689262, 38961169476, 16034544571, 35505062980, 64138178286],
    [55346917102, 39128941636, 16034544571, 35505062980, 64138178286],
    [53937630958, 39263159364, 16034544571, 35505062980, 64138178286],
    [],
    [60916952814, 35505062980, 16034544571, 35505062980, 64138178286],
    [38368374510, 61274866756, 16034544571, 35505062980, 64138178286]] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p1 : Pins 18 := pins 0
def f1 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 43434343434343434X
def p2 : Pins 18 := pins 1250999896491804
def f2 (i : Fin 18) : List Nat :=
  ([[55548243694, 4581298451, 50394282936, 4581298451, 64138178286],
    [55548243694, 9735259204, 50394282931, 4581298456, 64138178286],
    [55548243694, 9735259204, 50394282907, 4581298484, 64138178286],
    [55548243694, 9735259204, 50394282811, 4581298564, 64138178286],
    [55548243694, 9735259204, 50394282427, 4581299012, 64138178286],
    [55548243694, 9735259204, 50394280891, 4581300292, 64138178286],
    [55548243694, 9735259204, 50394274747, 4581307460, 64138178286],
    [55548243694, 9735259204, 50394250171, 4581327940, 64138178286],
    [55548243694, 9735259204, 50394151867, 4581442628, 64138178286],
    [55548243694, 9735259204, 50393758651, 4581770308, 64138178286],
    [55548243694, 9735259204, 50392185787, 4583605316, 64138178286],
    [55548243694, 9735259204, 50385894331, 4588848196, 64138178286],
    [55548243694, 9735259204, 50360728507, 4618208324, 64138178286],
    [55548243694, 9735259204, 50260065211, 4702094404, 64138178286],
    [55548243694, 9735259204, 49857412027, 5171856452, 64138178286],
    [55548243694, 9735259204, 48246799291, 6514033732, 64138178286],
    [55548243694, 9735259204, 37509381051, 14030226500, 64138178286],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p3 : Pins 18 := pins 0
def f3 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 343434343434343434
def p4 : Pins 18 := pins 10007999171934435
def f4 (i : Fin 18) : List Nat :=
  ([[55548243694, 9735259204, 50394282939, 4581298450, 64138178284],
    [55548243694, 9735259204, 50394282939, 4581298460, 64138178274],
    [55548243694, 9735259204, 50394282939, 4581298468, 64138178254],
    [55548243694, 9735259204, 50394282939, 4581298628, 64138178094],
    [55548243694, 9735259204, 50394282939, 4581298756, 64138177774],
    [55548243694, 9735259204, 50394282939, 4581301316, 64138175214],
    [55548243694, 9735259204, 50394282939, 4581303364, 64138170094],
    [55548243694, 9735259204, 50394282939, 4581344324, 64138129134],
    [55548243694, 9735259204, 50394282939, 4581377092, 64138047214],
    [55548243694, 9735259204, 50394282939, 4582032452, 64137391854],
    [55548243694, 9735259204, 50394282939, 4582556740, 64136081134],
    [55548243694, 9735259204, 50394282939, 4593042500, 64125595374],
    [55548243694, 9735259204, 50394282939, 4601431108, 64104623854],
    [55548243694, 9735259204, 50394282939, 4769203268, 63936851694],
    [55548243694, 9735259204, 50394282939, 4903420996, 63601307374],
    [55548243694, 9735259204, 50394282939, 7587775556, 60916952814],
    [55548243694, 9735259204, 50394282939, 9735259204, 55548243694],
    [55548243694, 9735259204, 50394282939, 52684932164, 12598570734]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 18 3).can [p0, p1, p2, p3, p4] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, last⟩, stop⟩
  change r4 = w at last
  subst w
  have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
  have h3 : r1 0 ≠ 2 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : r0 1 = 3 := e0.2.2.2 1 3 rfl
  have h7 : r1 1 ≠ 3 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : r0 2 = 2 := e0.2.2.2 2 2 rfl
  have h11 : r1 2 ≠ 2 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : r0 3 = 3 := e0.2.2.2 3 3 rfl
  have h15 : r1 3 ≠ 3 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : r0 4 = 2 := e0.2.2.2 4 2 rfl
  have h19 : r1 4 ≠ 2 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : r0 5 = 3 := e0.2.2.2 5 3 rfl
  have h23 : r1 5 ≠ 3 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : r0 6 = 2 := e0.2.2.2 6 2 rfl
  have h27 : r1 6 ≠ 2 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : r0 7 = 3 := e0.2.2.2 7 3 rfl
  have h31 : r1 7 ≠ 3 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : r0 8 = 2 := e0.2.2.2 8 2 rfl
  have h35 : r1 8 ≠ 2 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : r0 9 = 3 := e0.2.2.2 9 3 rfl
  have h39 : r1 9 ≠ 3 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : r0 10 = 2 := e0.2.2.2 10 2 rfl
  have h43 : r1 10 ≠ 2 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : r0 11 = 3 := e0.2.2.2 11 3 rfl
  have h47 : r1 11 ≠ 3 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : r0 12 = 2 := e0.2.2.2 12 2 rfl
  have h51 : r1 12 ≠ 2 := exclude (Ne.symm (e1.1 12)) h48
  have h52 : r0 13 = 3 := e0.2.2.2 13 3 rfl
  have h55 : r1 13 ≠ 3 := exclude (Ne.symm (e1.1 13)) h52
  have h56 : r0 14 = 2 := e0.2.2.2 14 2 rfl
  have h58 : r0 15 ≠ 2 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h56
  have h59 : r1 14 ≠ 2 := exclude (Ne.symm (e1.1 14)) h56
  have h60 : r0 15 ≠ 1 := (init 15) ▸ Ne.symm (e0.1 15)
  have h61 : r0 16 = 0 := e0.2.2.2 16 0 rfl
  have h64 : r1 16 ≠ 0 := exclude (Ne.symm (e1.1 16)) h61
  have h65 : r0 17 = 3 := e0.2.2.2 17 3 rfl
  have h67 : r1 17 ≠ 3 := exclude (Ne.symm (e1.1 17)) h65
  have h68 : r1 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h69 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
  have h70 : r2 0 = 3 := e2.2.2.2 0 3 rfl
  have h73 : r3 0 ≠ 3 := exclude (Ne.symm (e3.1 0)) h70
  have h74 : r2 1 = 2 := e2.2.2.2 1 2 rfl
  have h76 : r3 1 ≠ 2 := exclude (Ne.symm (e3.1 1)) h74
  have h77 : r2 2 = 3 := e2.2.2.2 2 3 rfl
  have h79 : r3 2 ≠ 3 := exclude (Ne.symm (e3.1 2)) h77
  have h80 : r2 3 = 2 := e2.2.2.2 3 2 rfl
  have h82 : r3 3 ≠ 2 := exclude (Ne.symm (e3.1 3)) h80
  have h83 : r2 4 = 3 := e2.2.2.2 4 3 rfl
  have h85 : r3 4 ≠ 3 := exclude (Ne.symm (e3.1 4)) h83
  have h86 : r2 5 = 2 := e2.2.2.2 5 2 rfl
  have h88 : r3 5 ≠ 2 := exclude (Ne.symm (e3.1 5)) h86
  have h89 : r2 6 = 3 := e2.2.2.2 6 3 rfl
  have h91 : r3 6 ≠ 3 := exclude (Ne.symm (e3.1 6)) h89
  have h92 : r2 7 = 2 := e2.2.2.2 7 2 rfl
  have h94 : r3 7 ≠ 2 := exclude (Ne.symm (e3.1 7)) h92
  have h95 : r2 8 = 3 := e2.2.2.2 8 3 rfl
  have h97 : r3 8 ≠ 3 := exclude (Ne.symm (e3.1 8)) h95
  have h98 : r2 9 = 2 := e2.2.2.2 9 2 rfl
  have h100 : r3 9 ≠ 2 := exclude (Ne.symm (e3.1 9)) h98
  have h101 : r2 10 = 3 := e2.2.2.2 10 3 rfl
  have h103 : r3 10 ≠ 3 := exclude (Ne.symm (e3.1 10)) h101
  have h104 : r2 11 = 2 := e2.2.2.2 11 2 rfl
  have h106 : r3 11 ≠ 2 := exclude (Ne.symm (e3.1 11)) h104
  have h107 : r2 12 = 3 := e2.2.2.2 12 3 rfl
  have h109 : r3 12 ≠ 3 := exclude (Ne.symm (e3.1 12)) h107
  have h110 : r2 13 = 2 := e2.2.2.2 13 2 rfl
  have h112 : r3 13 ≠ 2 := exclude (Ne.symm (e3.1 13)) h110
  have h113 : r2 14 = 3 := e2.2.2.2 14 3 rfl
  have h115 : r3 14 ≠ 3 := exclude (Ne.symm (e3.1 14)) h113
  have h116 : r2 15 = 2 := e2.2.2.2 15 2 rfl
  have h118 : r3 15 ≠ 2 := exclude (Ne.symm (e3.1 15)) h116
  have h119 : r2 16 = 3 := e2.2.2.2 16 3 rfl
  have h120 : r2 17 ≠ 3 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h119
  have h121 : r3 16 ≠ 3 := exclude (Ne.symm (e3.1 16)) h119
  have h122 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
  have h123 : r3 0 ≠ 1 := e3.2.2.1 0 (by decide)
  have h124 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
  have h125 : r4 0 = 2 := e4.2.2.2 0 2 rfl
  have h128 : r4 1 = 3 := e4.2.2.2 1 3 rfl
  have h131 : r4 2 = 2 := e4.2.2.2 2 2 rfl
  have h134 : r4 3 = 3 := e4.2.2.2 3 3 rfl
  have h137 : r4 4 = 2 := e4.2.2.2 4 2 rfl
  have h140 : r4 5 = 3 := e4.2.2.2 5 3 rfl
  have h143 : r4 6 = 2 := e4.2.2.2 6 2 rfl
  have h146 : r4 7 = 3 := e4.2.2.2 7 3 rfl
  have h149 : r4 8 = 2 := e4.2.2.2 8 2 rfl
  have h152 : r4 9 = 3 := e4.2.2.2 9 3 rfl
  have h155 : r4 10 = 2 := e4.2.2.2 10 2 rfl
  have h158 : r4 11 = 3 := e4.2.2.2 11 3 rfl
  have h161 : r4 12 = 2 := e4.2.2.2 12 2 rfl
  have h164 : r4 13 = 3 := e4.2.2.2 13 3 rfl
  have h167 : r4 14 = 2 := e4.2.2.2 14 2 rfl
  have h170 : r4 15 = 3 := e4.2.2.2 15 3 rfl
  have h173 : r4 16 = 2 := e4.2.2.2 16 2 rfl
  have h176 : r4 17 = 3 := e4.2.2.2 17 3 rfl
  have h194 : r0 15 ≠ 0 := exclude (e0.2.1 15 16 rfl) h61
  have h198 : r1 0 ≠ 3 := exclude (e2.1 0) h70
  have h199 : r1 1 ≠ 2 := exclude (e2.1 1) h74
  have h200 : r1 2 ≠ 3 := exclude (e2.1 2) h77
  have h201 : r1 3 ≠ 2 := exclude (e2.1 3) h80
  have h202 : r1 4 ≠ 3 := exclude (e2.1 4) h83
  have h203 : r1 5 ≠ 2 := exclude (e2.1 5) h86
  have h204 : r1 6 ≠ 3 := exclude (e2.1 6) h89
  have h205 : r1 7 ≠ 2 := exclude (e2.1 7) h92
  have h206 : r1 8 ≠ 3 := exclude (e2.1 8) h95
  have h207 : r1 9 ≠ 2 := exclude (e2.1 9) h98
  have h208 : r1 10 ≠ 3 := exclude (e2.1 10) h101
  have h209 : r1 11 ≠ 2 := exclude (e2.1 11) h104
  have h210 : r1 12 ≠ 3 := exclude (e2.1 12) h107
  have h211 : r1 13 ≠ 2 := exclude (e2.1 13) h110
  have h212 : r1 14 ≠ 3 := exclude (e2.1 14) h113
  have h213 : r1 15 ≠ 2 := exclude (e2.1 15) h116
  have h214 : r1 16 ≠ 3 := exclude (e2.1 16) h119
  have h249 : r3 0 ≠ 2 := exclude (e4.1 0) h125
  have h250 : r3 1 ≠ 3 := exclude (e4.1 1) h128
  have h251 : r3 2 ≠ 2 := exclude (e4.1 2) h131
  have h252 : r3 3 ≠ 3 := exclude (e4.1 3) h134
  have h253 : r3 4 ≠ 2 := exclude (e4.1 4) h137
  have h254 : r3 5 ≠ 3 := exclude (e4.1 5) h140
  have h255 : r3 6 ≠ 2 := exclude (e4.1 6) h143
  have h256 : r3 7 ≠ 3 := exclude (e4.1 7) h146
  have h257 : r3 8 ≠ 2 := exclude (e4.1 8) h149
  have h258 : r3 9 ≠ 3 := exclude (e4.1 9) h152
  have h259 : r3 10 ≠ 2 := exclude (e4.1 10) h155
  have h260 : r3 11 ≠ 3 := exclude (e4.1 11) h158
  have h261 : r3 12 ≠ 2 := exclude (e4.1 12) h161
  have h262 : r3 13 ≠ 3 := exclude (e4.1 13) h164
  have h263 : r3 14 ≠ 2 := exclude (e4.1 14) h167
  have h264 : r3 15 ≠ 3 := exclude (e4.1 15) h170
  have h265 : r3 16 ≠ 2 := exclude (e4.1 16) h173
  have h266 : r3 17 ≠ 3 := exclude (e4.1 17) h176
  have h286 : r0 15 = 3 := only3 (r0 15) h194 h60 h58
  have h287 : r1 15 ≠ 3 := exclude (Ne.symm (e1.1 15)) h286
  have h288 : r1 0 = 0 := only0 (r1 0) h68 h3 h198
  have h289 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h288
  have h290 : r1 1 = 1 := only1 (r1 1) h289 h199 h7
  have h291 : r1 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h290
  have h292 : r1 2 = 0 := only0 (r1 2) h291 h11 h200
  have h293 : r1 3 ≠ 0 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h292
  have h294 : r1 3 = 1 := only1 (r1 3) h293 h201 h15
  have h295 : r1 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h294
  have h296 : r1 4 = 0 := only0 (r1 4) h295 h19 h202
  have h297 : r1 5 ≠ 0 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h296
  have h298 : r1 5 = 1 := only1 (r1 5) h297 h203 h23
  have h299 : r1 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h298
  have h300 : r1 6 = 0 := only0 (r1 6) h299 h27 h204
  have h301 : r1 7 ≠ 0 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h300
  have h302 : r1 7 = 1 := only1 (r1 7) h301 h205 h31
  have h303 : r1 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h302
  have h304 : r1 8 = 0 := only0 (r1 8) h303 h35 h206
  have h305 : r1 9 ≠ 0 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h304
  have h306 : r1 9 = 1 := only1 (r1 9) h305 h207 h39
  have h307 : r1 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h306
  have h308 : r1 10 = 0 := only0 (r1 10) h307 h43 h208
  have h309 : r1 11 ≠ 0 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h308
  have h310 : r1 11 = 1 := only1 (r1 11) h309 h209 h47
  have h311 : r1 12 ≠ 1 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h310
  have h312 : r1 12 = 0 := only0 (r1 12) h311 h51 h210
  have h313 : r1 13 ≠ 0 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h312
  have h314 : r1 13 = 1 := only1 (r1 13) h313 h211 h55
  have h315 : r1 14 ≠ 1 := exclude (Ne.symm (e1.2.1 13 14 rfl)) h314
  have h316 : r1 14 = 0 := only0 (r1 14) h315 h59 h212
  have h317 : r1 15 ≠ 0 := exclude (Ne.symm (e1.2.1 14 15 rfl)) h316
  have h318 : r1 15 = 1 := only1 (r1 15) h317 h213 h287
  have h319 : r1 16 ≠ 1 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h318
  have h320 : r1 16 = 2 := only2 (r1 16) h64 h319 h214
  have h321 : r1 17 ≠ 2 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h320
  have h322 : r1 17 = 0 := only0 (r1 17) h69 h321 h67
  have h323 : r2 17 ≠ 0 := exclude (Ne.symm (e2.1 17)) h322
  have h324 : r2 17 = 2 := only2 (r2 17) h323 h122 h120
  have h325 : r3 17 ≠ 2 := exclude (Ne.symm (e3.1 17)) h324
  have h326 : r3 0 = 0 := only0 (r3 0) h123 h249 h73
  have h327 : r3 1 ≠ 0 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h326
  have h328 : r3 1 = 1 := only1 (r3 1) h327 h76 h250
  have h329 : r3 2 ≠ 1 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h328
  have h330 : r3 2 = 0 := only0 (r3 2) h329 h251 h79
  have h331 : r3 3 ≠ 0 := exclude (Ne.symm (e3.2.1 2 3 rfl)) h330
  have h332 : r3 3 = 1 := only1 (r3 3) h331 h82 h252
  have h333 : r3 4 ≠ 1 := exclude (Ne.symm (e3.2.1 3 4 rfl)) h332
  have h334 : r3 4 = 0 := only0 (r3 4) h333 h253 h85
  have h335 : r3 5 ≠ 0 := exclude (Ne.symm (e3.2.1 4 5 rfl)) h334
  have h336 : r3 5 = 1 := only1 (r3 5) h335 h88 h254
  have h337 : r3 6 ≠ 1 := exclude (Ne.symm (e3.2.1 5 6 rfl)) h336
  have h338 : r3 6 = 0 := only0 (r3 6) h337 h255 h91
  have h339 : r3 7 ≠ 0 := exclude (Ne.symm (e3.2.1 6 7 rfl)) h338
  have h340 : r3 7 = 1 := only1 (r3 7) h339 h94 h256
  have h341 : r3 8 ≠ 1 := exclude (Ne.symm (e3.2.1 7 8 rfl)) h340
  have h342 : r3 8 = 0 := only0 (r3 8) h341 h257 h97
  have h343 : r3 9 ≠ 0 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h342
  have h344 : r3 9 = 1 := only1 (r3 9) h343 h100 h258
  have h345 : r3 10 ≠ 1 := exclude (Ne.symm (e3.2.1 9 10 rfl)) h344
  have h346 : r3 10 = 0 := only0 (r3 10) h345 h259 h103
  have h347 : r3 11 ≠ 0 := exclude (Ne.symm (e3.2.1 10 11 rfl)) h346
  have h348 : r3 11 = 1 := only1 (r3 11) h347 h106 h260
  have h349 : r3 12 ≠ 1 := exclude (Ne.symm (e3.2.1 11 12 rfl)) h348
  have h350 : r3 12 = 0 := only0 (r3 12) h349 h261 h109
  have h351 : r3 13 ≠ 0 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h350
  have h352 : r3 13 = 1 := only1 (r3 13) h351 h112 h262
  have h353 : r3 14 ≠ 1 := exclude (Ne.symm (e3.2.1 13 14 rfl)) h352
  have h354 : r3 14 = 0 := only0 (r3 14) h353 h263 h115
  have h355 : r3 15 ≠ 0 := exclude (Ne.symm (e3.2.1 14 15 rfl)) h354
  have h356 : r3 15 = 1 := only1 (r3 15) h355 h118 h264
  have h357 : r3 16 ≠ 1 := exclude (Ne.symm (e3.2.1 15 16 rfl)) h356
  have h358 : r3 16 = 0 := only0 (r3 16) h357 h265 h121
  have h359 : r3 17 ≠ 0 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h358
  exact empty (r3 17) h359 h124 h325 h266

theorem realized : attained 18 3 5 52 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4]) [0, 2, 3] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    exact Fixed.done

end w18b3h5

namespace w15b2h7

-- 31313131313131.
def p0 : Pins 15 := pins 767912882891
def f0 (i : Fin 15) : List Nat :=
  ([[841097763, 769514974, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841097774, 769514963, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841097778, 769514983, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841097954, 769514807, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841098018, 769515127, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841100834, 769512311, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841101858, 769517431, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841146914, 769472375, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841163298, 769554295, 881363080, 153231906, 846690167, 768116872, 145891874],
    [841884194, 768833399, 881363080, 153231906, 846690167, 768116872, 145891874],
    [842146338, 770144119, 881363080, 153231906, 846690167, 768116872, 145891874],
    [853680674, 758609783, 881363080, 153231906, 846690167, 768116872, 145891874],
    [857874978, 779581303, 881363080, 153231906, 846690167, 768116872, 145891874],
    [237117986, 595031927, 881363080, 153231906, 846690167, 768116872, 145891874],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXX3
def p1 : Pins 15 := pins 13194139533312
def f1 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [572662306, 125269879, 747145352, 153231906, 846690167, 768116872, 145891874]] : List (List Nat)).getD i.val []

-- 1313131313131XX
def p2 : Pins 15 := pins 95989110361
def f2 (i : Fin 15) : List Nat :=
  ([[841097762, 769514972, 881363083, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769514971, 881363076, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769514951, 881363096, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769514935, 881363016, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769514615, 881363336, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769514359, 881362056, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769509239, 881367176, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769505143, 881346696, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769423223, 881428616, 153231906, 846690167, 768116872, 145891874],
    [841097762, 769357687, 881100936, 153231906, 846690167, 768116872, 145891874],
    [841097762, 768046967, 882411656, 153231906, 846690167, 768116872, 145891874],
    [841097762, 766998391, 877168776, 153231906, 846690167, 768116872, 145891874],
    [841097762, 611809143, 831031432, 186786338, 846690167, 768116872, 145891874],
    [],
    []] : List (List Nat)).getD i.val []

-- 313131313131.3X
def p3 : Pins 15 := pins 1661266080459
def f3 (i : Fin 15) : List Nat :=
  ([[841097762, 662140791, 210274440, 958538275, 584965598, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958538278, 584965587, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958538258, 584965607, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958538338, 584965431, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958538018, 584965751, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958539298, 584962935, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958534178, 584968055, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958554658, 584922999, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958472738, 585004919, 927500424, 145891874],
    [841097762, 662140791, 210274440, 958800418, 584284023, 927500424, 145891874],
    [841097762, 662140791, 210274440, 957489698, 585594743, 927500424, 145891874],
    [841097762, 662140791, 210274440, 996287010, 574060407, 927500424, 145891874],
    [],
    [841097762, 662140791, 143165576, 757211682, 846690167, 768116872, 145891874],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXX31X
def p4 : Pins 15 := pins 755914244096
def f4 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [841097762, 662140791, 210274440, 958538274, 595031927, 919111816, 145891874],
    [841097762, 662140791, 210274440, 958538274, 108492663, 566790280, 145891874],
    []] : List (List Nat)).getD i.val []

-- 13131313131XXXX
def p5 : Pins 15 := pins 1499829849
def f5 (i : Fin 15) : List Nat :=
  ([[841097762, 662140791, 210274440, 958538274, 584965596, 927500427, 145891884],
    [841097762, 662140791, 210274440, 958538274, 584965595, 927500420, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584965575, 927500440, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584965559, 927500360, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584965239, 927500680, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584964983, 927499400, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584959863, 927504520, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584955767, 927484040, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584873847, 927565960, 145891874],
    [841097762, 662140791, 210274440, 958538274, 584808311, 927238280, 145891874],
    [841097762, 662140791, 210274440, 958538274, 575108983, 924354696, 145891874],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- ...........3131
def p6 : Pins 15 := pins 6141803233280
def f6 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [841097762, 662140791, 210274440, 958538274, 578254711, 931694728, 149037602],
    [841097762, 662140791, 210274440, 958538274, 578254711, 885557384, 196223522],
    [841097762, 662140791, 210274440, 958538274, 578254711, 969443464, 213000738],
    [841097762, 662140791, 210274440, 958538274, 578254711, 231245960, 951198242]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 15 2).can [p0, p1, p2, p3, p4, p5, p6] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, last⟩, stop⟩
  change r6 = w at last
  subst w
  have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
  have h3 : r1 0 ≠ 2 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : r0 1 = 0 := e0.2.2.2 1 0 rfl
  have h7 : r1 1 ≠ 0 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : r0 2 = 2 := e0.2.2.2 2 2 rfl
  have h11 : r1 2 ≠ 2 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : r0 3 = 0 := e0.2.2.2 3 0 rfl
  have h15 : r1 3 ≠ 0 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : r0 4 = 2 := e0.2.2.2 4 2 rfl
  have h19 : r1 4 ≠ 2 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : r0 5 = 0 := e0.2.2.2 5 0 rfl
  have h23 : r1 5 ≠ 0 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : r0 6 = 2 := e0.2.2.2 6 2 rfl
  have h27 : r1 6 ≠ 2 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : r0 7 = 0 := e0.2.2.2 7 0 rfl
  have h31 : r1 7 ≠ 0 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : r0 8 = 2 := e0.2.2.2 8 2 rfl
  have h35 : r1 8 ≠ 2 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : r0 9 = 0 := e0.2.2.2 9 0 rfl
  have h39 : r1 9 ≠ 0 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : r0 10 = 2 := e0.2.2.2 10 2 rfl
  have h43 : r1 10 ≠ 2 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : r0 11 = 0 := e0.2.2.2 11 0 rfl
  have h47 : r1 11 ≠ 0 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : r0 12 = 2 := e0.2.2.2 12 2 rfl
  have h51 : r1 12 ≠ 2 := exclude (Ne.symm (e1.1 12)) h48
  have h52 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h55 : r1 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h52
  have h57 : r1 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h58 : r1 14 = 2 := e1.2.2.2 14 2 rfl
  have h60 : r2 14 ≠ 2 := exclude (Ne.symm (e2.1 14)) h58
  have h61 : r2 0 = 0 := e2.2.2.2 0 0 rfl
  have h65 : r2 1 = 2 := e2.2.2.2 1 2 rfl
  have h68 : r2 2 = 0 := e2.2.2.2 2 0 rfl
  have h71 : r2 3 = 2 := e2.2.2.2 3 2 rfl
  have h74 : r2 4 = 0 := e2.2.2.2 4 0 rfl
  have h77 : r2 5 = 2 := e2.2.2.2 5 2 rfl
  have h80 : r2 6 = 0 := e2.2.2.2 6 0 rfl
  have h83 : r2 7 = 2 := e2.2.2.2 7 2 rfl
  have h86 : r2 8 = 0 := e2.2.2.2 8 0 rfl
  have h89 : r2 9 = 2 := e2.2.2.2 9 2 rfl
  have h92 : r2 10 = 0 := e2.2.2.2 10 0 rfl
  have h95 : r2 11 = 2 := e2.2.2.2 11 2 rfl
  have h98 : r2 12 = 0 := e2.2.2.2 12 0 rfl
  have h99 : r2 13 ≠ 0 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h98
  have h101 : r2 14 ≠ 1 := e2.2.2.1 14 (by decide)
  have h102 : r3 0 = 2 := e3.2.2.2 0 2 rfl
  have h104 : r4 0 ≠ 2 := exclude (Ne.symm (e4.1 0)) h102
  have h105 : r3 1 = 0 := e3.2.2.2 1 0 rfl
  have h106 : r4 1 ≠ 0 := exclude (Ne.symm (e4.1 1)) h105
  have h107 : r3 2 = 2 := e3.2.2.2 2 2 rfl
  have h108 : r4 2 ≠ 2 := exclude (Ne.symm (e4.1 2)) h107
  have h109 : r3 3 = 0 := e3.2.2.2 3 0 rfl
  have h110 : r4 3 ≠ 0 := exclude (Ne.symm (e4.1 3)) h109
  have h111 : r3 4 = 2 := e3.2.2.2 4 2 rfl
  have h112 : r4 4 ≠ 2 := exclude (Ne.symm (e4.1 4)) h111
  have h113 : r3 5 = 0 := e3.2.2.2 5 0 rfl
  have h114 : r4 5 ≠ 0 := exclude (Ne.symm (e4.1 5)) h113
  have h115 : r3 6 = 2 := e3.2.2.2 6 2 rfl
  have h116 : r4 6 ≠ 2 := exclude (Ne.symm (e4.1 6)) h115
  have h117 : r3 7 = 0 := e3.2.2.2 7 0 rfl
  have h118 : r4 7 ≠ 0 := exclude (Ne.symm (e4.1 7)) h117
  have h119 : r3 8 = 2 := e3.2.2.2 8 2 rfl
  have h120 : r4 8 ≠ 2 := exclude (Ne.symm (e4.1 8)) h119
  have h121 : r3 9 = 0 := e3.2.2.2 9 0 rfl
  have h122 : r4 9 ≠ 0 := exclude (Ne.symm (e4.1 9)) h121
  have h123 : r3 10 = 2 := e3.2.2.2 10 2 rfl
  have h124 : r4 10 ≠ 2 := exclude (Ne.symm (e4.1 10)) h123
  have h125 : r3 11 = 0 := e3.2.2.2 11 0 rfl
  have h126 : r4 11 ≠ 0 := exclude (Ne.symm (e4.1 11)) h125
  have h127 : r3 13 = 2 := e3.2.2.2 13 2 rfl
  have h128 : r3 14 ≠ 2 := exclude (Ne.symm (e3.2.1 13 14 rfl)) h127
  have h130 : r3 14 ≠ 1 := e3.2.2.1 14 (by decide)
  have h131 : r4 0 ≠ 1 := e4.2.2.1 0 (by decide)
  have h132 : r4 12 = 2 := e4.2.2.2 12 2 rfl
  have h133 : r5 12 ≠ 2 := exclude (Ne.symm (e5.1 12)) h132
  have h134 : r4 13 = 0 := e4.2.2.2 13 0 rfl
  have h135 : r4 14 ≠ 0 := exclude (Ne.symm (e4.2.1 13 14 rfl)) h134
  have h136 : r5 13 ≠ 0 := exclude (Ne.symm (e5.1 13)) h134
  have h137 : r4 14 ≠ 1 := e4.2.2.1 14 (by decide)
  have h138 : r5 0 = 0 := e5.2.2.2 0 0 rfl
  have h142 : r5 1 = 2 := e5.2.2.2 1 2 rfl
  have h145 : r5 2 = 0 := e5.2.2.2 2 0 rfl
  have h148 : r5 3 = 2 := e5.2.2.2 3 2 rfl
  have h151 : r5 4 = 0 := e5.2.2.2 4 0 rfl
  have h154 : r5 5 = 2 := e5.2.2.2 5 2 rfl
  have h157 : r5 6 = 0 := e5.2.2.2 6 0 rfl
  have h160 : r5 7 = 2 := e5.2.2.2 7 2 rfl
  have h163 : r5 8 = 0 := e5.2.2.2 8 0 rfl
  have h166 : r5 9 = 2 := e5.2.2.2 9 2 rfl
  have h169 : r5 10 = 0 := e5.2.2.2 10 0 rfl
  have h170 : r5 11 ≠ 0 := exclude (Ne.symm (e5.2.1 10 11 rfl)) h169
  have h172 : r5 14 ≠ 1 := e5.2.2.1 14 (by decide)
  have h184 : r6 11 = 2 := e6.2.2.2 11 2 rfl
  have h187 : r6 12 = 0 := e6.2.2.2 12 0 rfl
  have h190 : r6 13 = 2 := e6.2.2.2 13 2 rfl
  have h193 : r6 14 = 0 := e6.2.2.2 14 0 rfl
  have h211 : r1 0 ≠ 0 := exclude (e2.1 0) h61
  have h212 : r1 1 ≠ 2 := exclude (e2.1 1) h65
  have h213 : r1 2 ≠ 0 := exclude (e2.1 2) h68
  have h214 : r1 3 ≠ 2 := exclude (e2.1 3) h71
  have h215 : r1 4 ≠ 0 := exclude (e2.1 4) h74
  have h216 : r1 5 ≠ 2 := exclude (e2.1 5) h77
  have h217 : r1 6 ≠ 0 := exclude (e2.1 6) h80
  have h218 : r1 7 ≠ 2 := exclude (e2.1 7) h83
  have h219 : r1 8 ≠ 0 := exclude (e2.1 8) h86
  have h220 : r1 9 ≠ 2 := exclude (e2.1 9) h89
  have h221 : r1 10 ≠ 0 := exclude (e2.1 10) h92
  have h222 : r1 11 ≠ 2 := exclude (e2.1 11) h95
  have h223 : r1 12 ≠ 0 := exclude (e2.1 12) h98
  have h224 : r1 13 ≠ 2 := exclude (e1.2.1 13 14 rfl) h58
  have h253 : r2 13 ≠ 2 := exclude (e3.1 13) h127
  have h281 : r4 0 ≠ 0 := exclude (e5.1 0) h138
  have h282 : r4 1 ≠ 2 := exclude (e5.1 1) h142
  have h283 : r4 2 ≠ 0 := exclude (e5.1 2) h145
  have h284 : r4 3 ≠ 2 := exclude (e5.1 3) h148
  have h285 : r4 4 ≠ 0 := exclude (e5.1 4) h151
  have h286 : r4 5 ≠ 2 := exclude (e5.1 5) h154
  have h287 : r4 6 ≠ 0 := exclude (e5.1 6) h157
  have h288 : r4 7 ≠ 2 := exclude (e5.1 7) h160
  have h289 : r4 8 ≠ 0 := exclude (e5.1 8) h163
  have h290 : r4 9 ≠ 2 := exclude (e5.1 9) h166
  have h291 : r4 10 ≠ 0 := exclude (e5.1 10) h169
  have h292 : r4 11 ≠ 2 := exclude (e4.2.1 11 12 rfl) h132
  have h320 : r5 11 ≠ 2 := exclude (e6.1 11) h184
  have h321 : r5 12 ≠ 0 := exclude (e6.1 12) h187
  have h322 : r5 13 ≠ 2 := exclude (e6.1 13) h190
  have h323 : r5 14 ≠ 0 := exclude (e6.1 14) h193
  have h331 : r1 0 = 3 := only3 (r1 0) h211 h57 h3
  have h332 : r1 1 ≠ 3 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h331
  have h333 : r1 1 = 1 := only1 (r1 1) h7 h212 h332
  have h334 : r1 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h333
  have h335 : r1 2 = 3 := only3 (r1 2) h213 h334 h11
  have h336 : r1 3 ≠ 3 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h335
  have h337 : r1 3 = 1 := only1 (r1 3) h15 h214 h336
  have h338 : r1 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h337
  have h339 : r1 4 = 3 := only3 (r1 4) h215 h338 h19
  have h340 : r1 5 ≠ 3 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h339
  have h341 : r1 5 = 1 := only1 (r1 5) h23 h216 h340
  have h342 : r1 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h341
  have h343 : r1 6 = 3 := only3 (r1 6) h217 h342 h27
  have h344 : r1 7 ≠ 3 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h343
  have h345 : r1 7 = 1 := only1 (r1 7) h31 h218 h344
  have h346 : r1 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h345
  have h347 : r1 8 = 3 := only3 (r1 8) h219 h346 h35
  have h348 : r1 9 ≠ 3 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h347
  have h349 : r1 9 = 1 := only1 (r1 9) h39 h220 h348
  have h350 : r1 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h349
  have h351 : r1 10 = 3 := only3 (r1 10) h221 h350 h43
  have h352 : r1 11 ≠ 3 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h351
  have h353 : r1 11 = 1 := only1 (r1 11) h47 h222 h352
  have h354 : r1 12 ≠ 1 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h353
  have h355 : r1 12 = 3 := only3 (r1 12) h223 h354 h51
  have h356 : r1 13 ≠ 3 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h355
  have h357 : r1 13 = 1 := only1 (r1 13) h55 h224 h356
  have h358 : r2 13 ≠ 1 := exclude (Ne.symm (e2.1 13)) h357
  have h359 : r2 13 = 3 := only3 (r2 13) h99 h358 h253
  have h360 : r2 14 ≠ 3 := exclude (Ne.symm (e2.2.1 13 14 rfl)) h359
  have h361 : r2 14 = 0 := only0 (r2 14) h101 h60 h360
  have h362 : r3 14 ≠ 0 := exclude (Ne.symm (e3.1 14)) h361
  have h363 : r3 14 = 3 := only3 (r3 14) h362 h130 h128
  have h364 : r4 14 ≠ 3 := exclude (Ne.symm (e4.1 14)) h363
  have h365 : r4 0 = 3 := only3 (r4 0) h281 h131 h104
  have h366 : r4 1 ≠ 3 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h365
  have h367 : r4 1 = 1 := only1 (r4 1) h106 h282 h366
  have h368 : r4 2 ≠ 1 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h367
  have h369 : r4 2 = 3 := only3 (r4 2) h283 h368 h108
  have h370 : r4 3 ≠ 3 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h369
  have h371 : r4 3 = 1 := only1 (r4 3) h110 h284 h370
  have h372 : r4 4 ≠ 1 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h371
  have h373 : r4 4 = 3 := only3 (r4 4) h285 h372 h112
  have h374 : r4 5 ≠ 3 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h373
  have h375 : r4 5 = 1 := only1 (r4 5) h114 h286 h374
  have h376 : r4 6 ≠ 1 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h375
  have h377 : r4 6 = 3 := only3 (r4 6) h287 h376 h116
  have h378 : r4 7 ≠ 3 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h377
  have h379 : r4 7 = 1 := only1 (r4 7) h118 h288 h378
  have h380 : r4 8 ≠ 1 := exclude (Ne.symm (e4.2.1 7 8 rfl)) h379
  have h381 : r4 8 = 3 := only3 (r4 8) h289 h380 h120
  have h382 : r4 9 ≠ 3 := exclude (Ne.symm (e4.2.1 8 9 rfl)) h381
  have h383 : r4 9 = 1 := only1 (r4 9) h122 h290 h382
  have h384 : r4 10 ≠ 1 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h383
  have h385 : r4 10 = 3 := only3 (r4 10) h291 h384 h124
  have h386 : r4 11 ≠ 3 := exclude (Ne.symm (e4.2.1 10 11 rfl)) h385
  have h387 : r4 11 = 1 := only1 (r4 11) h126 h292 h386
  have h388 : r5 11 ≠ 1 := exclude (Ne.symm (e5.1 11)) h387
  have h389 : r4 14 = 2 := only2 (r4 14) h135 h137 h364
  have h390 : r5 14 ≠ 2 := exclude (Ne.symm (e5.1 14)) h389
  have h391 : r5 11 = 3 := only3 (r5 11) h170 h388 h320
  have h392 : r5 12 ≠ 3 := exclude (Ne.symm (e5.2.1 11 12 rfl)) h391
  have h393 : r5 12 = 1 := only1 (r5 12) h321 h133 h392
  have h394 : r5 13 ≠ 1 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h393
  have h395 : r5 13 = 3 := only3 (r5 13) h136 h394 h322
  have h396 : r5 14 ≠ 3 := exclude (Ne.symm (e5.2.1 13 14 rfl)) h395
  exact empty (r5 14) h323 h172 h390 h396

theorem realized : attained 15 2 7 58 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6]) [0, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    exact Fixed.done

end w15b2h7

namespace w15b3h7

-- 1X31X31X3131313
def p0 : Pins 15 := pins 13962049848001
def f0 (i : Fin 15) : List Nat :=
  ([[572705571, 930685518, 143580388, 645155230, 857874979, 165535198, 747145352],
    [],
    [572705592, 930685518, 143580388, 645155230, 857874979, 165535198, 747145352],
    [572705004, 930685766, 143580728, 645155230, 857874979, 165535198, 747145352],
    [],
    [572706348, 930685766, 143580728, 645155230, 857874979, 165535198, 747145352],
    [572668716, 930734662, 143537976, 645155230, 857874979, 165535198, 747145352],
    [],
    [572754732, 930734662, 143537976, 645155230, 857874979, 165535198, 747145352],
    [573492012, 930161222, 143374136, 645155230, 857874979, 165535198, 747145352],
    [573754156, 929899078, 143374136, 645155230, 857874979, 165535198, 747145352],
    [585288492, 924656198, 143374136, 645155230, 857874979, 165535198, 747145352],
    [589482796, 920461894, 143374136, 645155230, 857874979, 165535198, 747145352],
    [774032172, 836575814, 143374136, 645155230, 857874979, 165535198, 747145352],
    [841141036, 769466950, 143374136, 645155230, 857874979, 165535198, 747145352]] : List (List Nat)).getD i.val []

-- 3X12X13X2XXXXXX
def p1 : Pins 15 := pins 34374723
def f1 (i : Fin 15) : List Nat :=
  ([[572705580, 930685515, 143580388, 645155230, 857874979, 165535198, 747145352],
    [],
    [572705580, 930685554, 143580356, 645155230, 857874979, 165535198, 747145352],
    [572705580, 930685318, 143580728, 645155230, 857874979, 165535198, 747145352],
    [],
    [572705580, 930686022, 143577656, 645155230, 857874979, 165535198, 747145352],
    [572705580, 930681414, 143583032, 645155230, 857874979, 165535198, 747145352],
    [],
    [572705580, 930554438, 143243064, 645155230, 857874979, 165535198, 747145352],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 1XXXXXXXXX13131
def p2 : Pins 15 := pins 6142876975105
def f2 (i : Fin 15) : List Nat :=
  ([[572705580, 930685510, 143580387, 645155224, 857874979, 165535198, 747145352],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [572705580, 927539782, 143898424, 642009502, 857874979, 165535198, 747145352],
    [572705580, 933044806, 147568440, 645155230, 857874979, 165535198, 747145352],
    [572705580, 886907462, 160151352, 645155230, 857874979, 165535198, 747145352],
    [572705580, 970793542, 210483000, 645155230, 857874979, 165535198, 747145352],
    [572705580, 232596038, 948680504, 645155230, 857874979, 165535198, 747145352]] : List (List Nat)).getD i.val []

-- XX23231212.2323
def p3 : Pins 15 := pins 14517279237760
def f3 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [572705580, 930685510, 143580376, 645155206, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143580344, 645155294, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143580472, 645154974, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143579960, 645156254, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143574840, 645167518, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143554360, 645171614, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143439672, 645351838, 857874979, 165535198, 747145352],
    [572705580, 930685510, 143111992, 645417374, 857874979, 165535198, 747145352],
    [],
    [572705580, 930685510, 143580396, 640960923, 862069282, 154630007, 747145352],
    [572705580, 930685510, 143580396, 661932443, 853680674, 154630007, 747145352],
    [572705580, 930685510, 143580396, 578046363, 887235106, 154630007, 747145352],
    [572705580, 930685510, 143580396, 913590683, 753017378, 154630007, 747145352]] : List (List Nat)).getD i.val []

-- X1313131313XXXX
def p4 : Pins 15 := pins 3408704200
def f4 (i : Fin 15) : List Nat :=
  ([[],
    [572705580, 930685510, 143580396, 645155218, 857874980, 165535186, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857874994, 165535207, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857875042, 165535031, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857875234, 165535351, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857876002, 165532535, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857870882, 165537655, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857924130, 165492599, 747145352],
    [572705580, 930685510, 143580396, 645155227, 857809442, 165574519, 747145352],
    [572705580, 930685510, 143580396, 645155227, 858661410, 164853623, 747145352],
    [572705580, 930685510, 143580396, 644106651, 856826402, 166164343, 747145352],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXX2X1
def p5 : Pins 15 := pins 4535485464576
def f5 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [572705580, 930685510, 143580396, 645155227, 824320546, 108492663, 747145352],
    [],
    [572705580, 930685510, 143580396, 645155227, 149037602, 825718647, 747145352]] : List (List Nat)).getD i.val []

-- 1313131313131X3
def p6 : Pins 15 := pins 13290128643673
def f6 (i : Fin 15) : List Nat :=
  ([[572705580, 930685510, 143580396, 645155227, 857874978, 165535196, 747145355],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165535195, 747145356],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165535175, 747145400],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165535159, 747145416],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165534839, 747146120],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165534583, 747146376],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165529463, 747157640],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165525367, 747161736],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165443447, 747341960],
    [572705580, 930685510, 143580396, 645155227, 857874978, 165377911, 747407496],
    [572705580, 930685510, 143580396, 645155227, 857874978, 164067191, 750291080],
    [572705580, 930685510, 143580396, 645155227, 857874978, 163018615, 751339656],
    [572705580, 930685510, 143580396, 645155227, 954343970, 221738871, 596150408],
    [],
    [572705580, 930685510, 143580396, 645155227, 954343970, 221738871, 948471944]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 15 3).can [p0, p1, p2, p3, p4, p5, p6] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, last⟩, stop⟩
  change r6 = w at last
  subst w
  have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
  have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
  have h4 : r0 1 ≠ 1 := (init 1) ▸ Ne.symm (e0.1 1)
  have h5 : r0 2 = 2 := e0.2.2.2 2 2 rfl
  have h9 : r0 3 = 0 := e0.2.2.2 3 0 rfl
  have h11 : r0 4 ≠ 0 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h9
  have h13 : r0 4 ≠ 1 := (init 4) ▸ Ne.symm (e0.1 4)
  have h14 : r0 5 = 2 := e0.2.2.2 5 2 rfl
  have h18 : r0 6 = 0 := e0.2.2.2 6 0 rfl
  have h20 : r0 7 ≠ 0 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h18
  have h22 : r0 7 ≠ 1 := (init 7) ▸ Ne.symm (e0.1 7)
  have h23 : r0 8 = 2 := e0.2.2.2 8 2 rfl
  have h27 : r0 9 = 0 := e0.2.2.2 9 0 rfl
  have h30 : r1 9 ≠ 0 := exclude (Ne.symm (e1.1 9)) h27
  have h31 : r0 10 = 2 := e0.2.2.2 10 2 rfl
  have h34 : r1 10 ≠ 2 := exclude (Ne.symm (e1.1 10)) h31
  have h35 : r0 11 = 0 := e0.2.2.2 11 0 rfl
  have h38 : r1 11 ≠ 0 := exclude (Ne.symm (e1.1 11)) h35
  have h39 : r0 12 = 2 := e0.2.2.2 12 2 rfl
  have h42 : r1 12 ≠ 2 := exclude (Ne.symm (e1.1 12)) h39
  have h43 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h46 : r1 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h43
  have h47 : r0 14 = 2 := e0.2.2.2 14 2 rfl
  have h49 : r1 14 ≠ 2 := exclude (Ne.symm (e1.1 14)) h47
  have h50 : r1 0 = 2 := e1.2.2.2 0 2 rfl
  have h52 : r1 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h50
  have h54 : r1 2 = 0 := e1.2.2.2 2 0 rfl
  have h55 : r2 2 ≠ 0 := exclude (Ne.symm (e2.1 2)) h54
  have h56 : r1 3 = 1 := e1.2.2.2 3 1 rfl
  have h57 : r1 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h56
  have h58 : r2 3 ≠ 1 := exclude (Ne.symm (e2.1 3)) h56
  have h59 : r1 5 = 0 := e1.2.2.2 5 0 rfl
  have h60 : r2 5 ≠ 0 := exclude (Ne.symm (e2.1 5)) h59
  have h61 : r1 6 = 2 := e1.2.2.2 6 2 rfl
  have h62 : r1 7 ≠ 2 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h61
  have h63 : r2 6 ≠ 2 := exclude (Ne.symm (e2.1 6)) h61
  have h64 : r1 8 = 1 := e1.2.2.2 8 1 rfl
  have h65 : r1 9 ≠ 1 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h64
  have h66 : r2 8 ≠ 1 := exclude (Ne.symm (e2.1 8)) h64
  have h67 : r1 14 ≠ 1 := e1.2.2.1 14 (by decide)
  have h68 : r2 0 = 0 := e2.2.2.2 0 0 rfl
  have h70 : r2 1 ≠ 0 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h68
  have h71 : r3 0 ≠ 0 := exclude (Ne.symm (e3.1 0)) h68
  have h72 : r2 10 = 0 := e2.2.2.2 10 0 rfl
  have h75 : r2 11 = 2 := e2.2.2.2 11 2 rfl
  have h78 : r2 12 = 0 := e2.2.2.2 12 0 rfl
  have h81 : r2 13 = 2 := e2.2.2.2 13 2 rfl
  have h84 : r2 14 = 0 := e2.2.2.2 14 0 rfl
  have h87 : r3 0 ≠ 1 := e3.2.2.1 0 (by decide)
  have h88 : r3 2 = 1 := e3.2.2.2 2 1 rfl
  have h91 : r3 3 = 2 := e3.2.2.2 3 2 rfl
  have h94 : r3 4 = 1 := e3.2.2.2 4 1 rfl
  have h97 : r3 5 = 2 := e3.2.2.2 5 2 rfl
  have h100 : r3 6 = 0 := e3.2.2.2 6 0 rfl
  have h103 : r3 7 = 1 := e3.2.2.2 7 1 rfl
  have h106 : r3 8 = 0 := e3.2.2.2 8 0 rfl
  have h109 : r3 9 = 1 := e3.2.2.2 9 1 rfl
  have h112 : r3 11 = 1 := e3.2.2.2 11 1 rfl
  have h114 : r4 11 ≠ 1 := exclude (Ne.symm (e4.1 11)) h112
  have h115 : r3 12 = 2 := e3.2.2.2 12 2 rfl
  have h116 : r4 12 ≠ 2 := exclude (Ne.symm (e4.1 12)) h115
  have h117 : r3 13 = 1 := e3.2.2.2 13 1 rfl
  have h119 : r4 13 ≠ 1 := exclude (Ne.symm (e4.1 13)) h117
  have h120 : r3 14 = 2 := e3.2.2.2 14 2 rfl
  have h121 : r4 14 ≠ 2 := exclude (Ne.symm (e4.1 14)) h120
  have h122 : r4 0 ≠ 1 := e4.2.2.1 0 (by decide)
  have h123 : r4 1 = 0 := e4.2.2.2 1 0 rfl
  have h125 : r5 1 ≠ 0 := exclude (Ne.symm (e5.1 1)) h123
  have h126 : r4 2 = 2 := e4.2.2.2 2 2 rfl
  have h127 : r5 2 ≠ 2 := exclude (Ne.symm (e5.1 2)) h126
  have h128 : r4 3 = 0 := e4.2.2.2 3 0 rfl
  have h130 : r5 3 ≠ 0 := exclude (Ne.symm (e5.1 3)) h128
  have h131 : r4 4 = 2 := e4.2.2.2 4 2 rfl
  have h132 : r5 4 ≠ 2 := exclude (Ne.symm (e5.1 4)) h131
  have h133 : r4 5 = 0 := e4.2.2.2 5 0 rfl
  have h134 : r5 5 ≠ 0 := exclude (Ne.symm (e5.1 5)) h133
  have h135 : r4 6 = 2 := e4.2.2.2 6 2 rfl
  have h137 : r5 6 ≠ 2 := exclude (Ne.symm (e5.1 6)) h135
  have h138 : r4 7 = 0 := e4.2.2.2 7 0 rfl
  have h139 : r5 7 ≠ 0 := exclude (Ne.symm (e5.1 7)) h138
  have h140 : r4 8 = 2 := e4.2.2.2 8 2 rfl
  have h142 : r5 8 ≠ 2 := exclude (Ne.symm (e5.1 8)) h140
  have h143 : r4 9 = 0 := e4.2.2.2 9 0 rfl
  have h145 : r5 9 ≠ 0 := exclude (Ne.symm (e5.1 9)) h143
  have h146 : r4 10 = 2 := e4.2.2.2 10 2 rfl
  have h147 : r4 11 ≠ 2 := exclude (Ne.symm (e4.2.1 10 11 rfl)) h146
  have h148 : r5 10 ≠ 2 := exclude (Ne.symm (e5.1 10)) h146
  have h149 : r4 14 ≠ 1 := e4.2.2.1 14 (by decide)
  have h150 : r5 0 ≠ 1 := e5.2.2.1 0 (by decide)
  have h151 : r5 12 = 1 := e5.2.2.2 12 1 rfl
  have h152 : r5 13 ≠ 1 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h151
  have h154 : r5 14 = 0 := e5.2.2.2 14 0 rfl
  have h157 : r6 0 = 0 := e6.2.2.2 0 0 rfl
  have h160 : r6 1 = 2 := e6.2.2.2 1 2 rfl
  have h163 : r6 2 = 0 := e6.2.2.2 2 0 rfl
  have h166 : r6 3 = 2 := e6.2.2.2 3 2 rfl
  have h169 : r6 4 = 0 := e6.2.2.2 4 0 rfl
  have h172 : r6 5 = 2 := e6.2.2.2 5 2 rfl
  have h175 : r6 6 = 0 := e6.2.2.2 6 0 rfl
  have h178 : r6 7 = 2 := e6.2.2.2 7 2 rfl
  have h181 : r6 8 = 0 := e6.2.2.2 8 0 rfl
  have h184 : r6 9 = 2 := e6.2.2.2 9 2 rfl
  have h187 : r6 10 = 0 := e6.2.2.2 10 0 rfl
  have h190 : r6 11 = 2 := e6.2.2.2 11 2 rfl
  have h193 : r6 12 = 0 := e6.2.2.2 12 0 rfl
  have h194 : r6 13 ≠ 0 := exclude (Ne.symm (e6.2.1 12 13 rfl)) h193
  have h195 : r6 13 ≠ 1 := stop 13
  have h196 : r6 14 = 2 := e6.2.2.2 14 2 rfl
  have h200 : r0 1 ≠ 2 := exclude (e0.2.1 1 2 rfl) h5
  have h204 : r0 4 ≠ 2 := exclude (e0.2.1 4 5 rfl) h14
  have h208 : r0 7 ≠ 2 := exclude (e0.2.1 7 8 rfl) h23
  have h218 : r1 1 ≠ 0 := exclude (e1.2.1 1 2 rfl) h54
  have h223 : r1 4 ≠ 0 := exclude (e1.2.1 4 5 rfl) h59
  have h228 : r1 7 ≠ 1 := exclude (e1.2.1 7 8 rfl) h64
  have h231 : r1 10 ≠ 0 := exclude (e2.1 10) h72
  have h232 : r1 11 ≠ 2 := exclude (e2.1 11) h75
  have h233 : r1 12 ≠ 0 := exclude (e2.1 12) h78
  have h234 : r1 13 ≠ 2 := exclude (e2.1 13) h81
  have h235 : r1 14 ≠ 0 := exclude (e2.1 14) h84
  have h237 : r2 2 ≠ 1 := exclude (e3.1 2) h88
  have h238 : r2 3 ≠ 2 := exclude (e3.1 3) h91
  have h239 : r2 4 ≠ 1 := exclude (e3.1 4) h94
  have h240 : r2 5 ≠ 2 := exclude (e3.1 5) h97
  have h241 : r2 6 ≠ 0 := exclude (e3.1 6) h100
  have h242 : r2 7 ≠ 1 := exclude (e3.1 7) h103
  have h243 : r2 8 ≠ 0 := exclude (e3.1 8) h106
  have h244 : r2 9 ≠ 0 := exclude (e2.2.1 9 10 rfl) h72
  have h245 : r2 9 ≠ 1 := exclude (e3.1 9) h109
  have h256 : r3 1 ≠ 0 := exclude (e4.1 1) h123
  have h257 : r3 1 ≠ 1 := exclude (e3.2.1 1 2 rfl) h88
  have h282 : r4 0 ≠ 0 := exclude (e4.2.1 0 1 rfl) h123
  have h300 : r4 12 ≠ 1 := exclude (e5.1 12) h151
  have h301 : r4 14 ≠ 0 := exclude (e5.1 14) h154
  have h302 : r5 0 ≠ 0 := exclude (e6.1 0) h157
  have h303 : r5 1 ≠ 2 := exclude (e6.1 1) h160
  have h304 : r5 2 ≠ 0 := exclude (e6.1 2) h163
  have h305 : r5 3 ≠ 2 := exclude (e6.1 3) h166
  have h306 : r5 4 ≠ 0 := exclude (e6.1 4) h169
  have h307 : r5 5 ≠ 2 := exclude (e6.1 5) h172
  have h308 : r5 6 ≠ 0 := exclude (e6.1 6) h175
  have h309 : r5 7 ≠ 2 := exclude (e6.1 7) h178
  have h310 : r5 8 ≠ 0 := exclude (e6.1 8) h181
  have h311 : r5 9 ≠ 2 := exclude (e6.1 9) h184
  have h312 : r5 10 ≠ 0 := exclude (e6.1 10) h187
  have h313 : r5 11 ≠ 1 := exclude (e5.2.1 11 12 rfl) h151
  have h314 : r5 11 ≠ 2 := exclude (e6.1 11) h190
  have h318 : r5 13 ≠ 0 := exclude (e5.2.1 13 14 rfl) h154
  have h335 : r6 13 ≠ 2 := exclude (e6.2.1 13 14 rfl) h196
  have h337 : r0 1 = 3 := only3 (r0 1) h2 h4 h200
  have h338 : r1 1 ≠ 3 := exclude (Ne.symm (e1.1 1)) h337
  have h339 : r0 4 = 3 := only3 (r0 4) h11 h13 h204
  have h340 : r1 4 ≠ 3 := exclude (Ne.symm (e1.1 4)) h339
  have h341 : r0 7 = 3 := only3 (r0 7) h20 h22 h208
  have h342 : r1 7 ≠ 3 := exclude (Ne.symm (e1.1 7)) h341
  have h343 : r1 1 = 1 := only1 (r1 1) h218 h52 h338
  have h344 : r2 1 ≠ 1 := exclude (Ne.symm (e2.1 1)) h343
  have h345 : r1 4 = 2 := only2 (r1 4) h223 h57 h340
  have h346 : r2 4 ≠ 2 := exclude (Ne.symm (e2.1 4)) h345
  have h347 : r1 7 = 0 := only0 (r1 7) h228 h62 h342
  have h348 : r2 7 ≠ 0 := exclude (Ne.symm (e2.1 7)) h347
  have h349 : r1 14 = 3 := only3 (r1 14) h235 h67 h49
  have h351 : r4 14 = 3 := only3 (r4 14) h301 h149 h121
  have h352 : r6 13 = 3 := only3 (r6 13) h194 h195 h335
  have h353 : r1 13 ≠ 3 := exclude (e1.2.1 13 14 rfl) h349
  have h354 : r4 13 ≠ 3 := exclude (e4.2.1 13 14 rfl) h351
  have h355 : r5 13 ≠ 3 := exclude (e6.1 13) h352
  have h356 : r1 13 = 1 := only1 (r1 13) h46 h234 h353
  have h357 : r5 13 = 2 := only2 (r5 13) h318 h152 h355
  have h358 : r1 12 ≠ 1 := exclude (e1.2.1 12 13 rfl) h356
  have h359 : r4 13 ≠ 2 := exclude (e5.1 13) h357
  have h360 : r1 12 = 3 := only3 (r1 12) h233 h358 h42
  have h361 : r4 13 = 0 := only0 (r4 13) h119 h359 h354
  have h362 : r1 11 ≠ 3 := exclude (e1.2.1 11 12 rfl) h360
  have h363 : r4 12 ≠ 0 := exclude (e4.2.1 12 13 rfl) h361
  have h364 : r1 11 = 1 := only1 (r1 11) h38 h232 h362
  have h365 : r4 12 = 3 := only3 (r4 12) h363 h300 h116
  have h366 : r1 10 ≠ 1 := exclude (e1.2.1 10 11 rfl) h364
  have h367 : r4 11 ≠ 3 := exclude (e4.2.1 11 12 rfl) h365
  have h368 : r1 10 = 3 := only3 (r1 10) h231 h366 h34
  have h369 : r4 11 = 0 := only0 (r4 11) h114 h147 h367
  have h370 : r5 11 ≠ 0 := exclude (Ne.symm (e5.1 11)) h369
  have h371 : r5 11 = 3 := only3 (r5 11) h370 h313 h314
  have h372 : r1 9 ≠ 3 := exclude (e1.2.1 9 10 rfl) h368
  have h373 : r5 10 ≠ 3 := exclude (e5.2.1 10 11 rfl) h371
  have h374 : r1 9 = 2 := only2 (r1 9) h30 h65 h372
  have h375 : r2 9 ≠ 2 := exclude (Ne.symm (e2.1 9)) h374
  have h376 : r2 9 = 3 := only3 (r2 9) h244 h245 h375
  have h377 : r5 10 = 1 := only1 (r5 10) h312 h148 h373
  have h378 : r2 8 ≠ 3 := exclude (e2.2.1 8 9 rfl) h376
  have h379 : r5 9 ≠ 1 := exclude (e5.2.1 9 10 rfl) h377
  have h380 : r2 8 = 2 := only2 (r2 8) h243 h66 h378
  have h381 : r5 9 = 3 := only3 (r5 9) h145 h379 h311
  have h382 : r2 7 ≠ 2 := exclude (e2.2.1 7 8 rfl) h380
  have h383 : r5 8 ≠ 3 := exclude (e5.2.1 8 9 rfl) h381
  have h384 : r2 7 = 3 := only3 (r2 7) h348 h242 h382
  have h385 : r5 8 = 1 := only1 (r5 8) h310 h142 h383
  have h386 : r2 6 ≠ 3 := exclude (e2.2.1 6 7 rfl) h384
  have h387 : r5 7 ≠ 1 := exclude (e5.2.1 7 8 rfl) h385
  have h388 : r2 6 = 1 := only1 (r2 6) h241 h63 h386
  have h389 : r5 7 = 3 := only3 (r5 7) h139 h387 h309
  have h390 : r2 5 ≠ 1 := exclude (e2.2.1 5 6 rfl) h388
  have h391 : r5 6 ≠ 3 := exclude (e5.2.1 6 7 rfl) h389
  have h392 : r2 5 = 3 := only3 (r2 5) h60 h390 h240
  have h393 : r5 6 = 1 := only1 (r5 6) h308 h137 h391
  have h394 : r2 4 ≠ 3 := exclude (e2.2.1 4 5 rfl) h392
  have h395 : r5 5 ≠ 1 := exclude (e5.2.1 5 6 rfl) h393
  have h396 : r2 4 = 0 := only0 (r2 4) h239 h346 h394
  have h397 : r5 5 = 3 := only3 (r5 5) h134 h395 h307
  have h398 : r2 3 ≠ 0 := exclude (e2.2.1 3 4 rfl) h396
  have h399 : r5 4 ≠ 3 := exclude (e5.2.1 4 5 rfl) h397
  have h400 : r2 3 = 3 := only3 (r2 3) h398 h58 h238
  have h401 : r5 4 = 1 := only1 (r5 4) h306 h132 h399
  have h402 : r2 2 ≠ 3 := exclude (e2.2.1 2 3 rfl) h400
  have h403 : r5 3 ≠ 1 := exclude (e5.2.1 3 4 rfl) h401
  have h404 : r2 2 = 2 := only2 (r2 2) h55 h237 h402
  have h405 : r5 3 = 3 := only3 (r5 3) h130 h403 h305
  have h406 : r2 1 ≠ 2 := exclude (e2.2.1 1 2 rfl) h404
  have h407 : r5 2 ≠ 3 := exclude (e5.2.1 2 3 rfl) h405
  have h408 : r2 1 = 3 := only3 (r2 1) h70 h344 h406
  have h409 : r3 1 ≠ 3 := exclude (Ne.symm (e3.1 1)) h408
  have h410 : r3 1 = 2 := only2 (r3 1) h256 h257 h409
  have h411 : r5 2 = 1 := only1 (r5 2) h304 h127 h407
  have h412 : r3 0 ≠ 2 := exclude (e3.2.1 0 1 rfl) h410
  have h413 : r5 1 ≠ 1 := exclude (e5.2.1 1 2 rfl) h411
  have h414 : r3 0 = 3 := only3 (r3 0) h71 h87 h412
  have h415 : r4 0 ≠ 3 := exclude (Ne.symm (e4.1 0)) h414
  have h416 : r4 0 = 2 := only2 (r4 0) h282 h122 h415
  have h417 : r5 0 ≠ 2 := exclude (Ne.symm (e5.1 0)) h416
  have h418 : r5 0 = 3 := only3 (r5 0) h302 h150 h417
  have h419 : r5 1 ≠ 3 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h418
  exact empty (r5 1) h125 h413 h303 h419

theorem realized : attained 15 3 7 62 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6]) [0, 1, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    exact Fixed.done

end w15b3h7

namespace w18b2h7

-- ..................
def p0 : Pins 18 := pins 0
def f0 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 131313131313131313
def p1 : Pins 18 := pins 7148570837096025
def f1 (i : Fin 18) : List Nat :=
  ([[9162596908, 36650387595, 59556879836, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387588, 59556879835, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387608, 59556879815, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387528, 59556879799, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387848, 59556879479, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650386568, 59556879223, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650391688, 59556874103, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650371208, 59556870007, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650453128, 59556788087, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650125448, 59556722551, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36651436168, 59555411831, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36646193288, 59554363255, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36667164808, 59533391735, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36583278728, 59516614519, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 36918823048, 59181070199, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 35576645768, 58912634743, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 40945354888, 53543925623, 9162596898, 53830256776, 49248958327, 9162596898],
    [9162596898, 53830256776, 49248958327, 9162596898, 53830256776, 49248958327, 9162596898]] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p2 : Pins 18 := pins 0
def f2 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 31313131313131313X
def p3 : Pins 18 := pins 893571354637003
def f3 (i : Fin 18) : List Nat :=
  ([[9162596898, 36650387592, 59556879838, 9162596899, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556879827, 9162596902, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556879847, 9162596882, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556879671, 9162596962, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556879991, 9162596642, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556877175, 9162597922, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556882295, 9162592802, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556837239, 9162613282, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556919159, 9162531362, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59556198263, 9162859042, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59557508983, 9161548322, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59545974647, 9166791202, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59566946167, 9145819682, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59382396791, 9229705762, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 59717941111, 8894161442, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 56765151095, 10236338722, 53830256776, 49248958327, 9162596898],
    [9162596898, 36650387592, 10594252663, 39227367970, 53830256776, 49248958327, 9162596898],
    []] : List (List Nat)).getD i.val []

-- 13131313131313131X
def p4 : Pins 18 := pins 393171396040281
def f4 (i : Fin 18) : List Nat :=
  ([[9162596898, 36650387592, 14889219959, 60702204450, 36650387595, 59556879836, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387588, 59556879835, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387608, 59556879815, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387528, 59556879799, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387848, 59556879479, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650386568, 59556879223, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650391688, 59556874103, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650371208, 59556870007, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650453128, 59556788087, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650125448, 59556722551, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36651436168, 59555411831, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36646193288, 59554363255, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36667164808, 59533391735, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36583278728, 59516614519, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 36918823048, 59181070199, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 35576645768, 58912634743, 9162596898],
    [9162596898, 36650387592, 14889219959, 60702204450, 6585616520, 36364056439, 9162596898],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p5 : Pins 18 := pins 0
def f5 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 313131313131313131
def p6 : Pins 18 := pins 3145371168322251
def f6 (i : Fin 18) : List Nat :=
  ([[9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556879838, 9162596899],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556879827, 9162596910],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556879847, 9162596914],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556879671, 9162597090],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556879991, 9162597154],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556877175, 9162599970],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556882295, 9162600994],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556837239, 9162646050],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556919159, 9162662434],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59556198263, 9163383330],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59557508983, 9163645474],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59545974647, 9175179810],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59566946167, 9179374114],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59382396791, 9363923490],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 59717941111, 9431032354],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 56765151095, 12383822370],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 62133860215, 13457564194],
    [9162596898, 36650387592, 14889219959, 60702204450, 36650387592, 14889219959, 60702204450]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 18 2).can [p0, p1, p2, p3, p4, p5, p6] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, last⟩, stop⟩
  change r6 = w at last
  subst w
  have h18 : r1 0 = 0 := e1.2.2.2 0 0 rfl
  have h21 : r2 0 ≠ 0 := exclude (Ne.symm (e2.1 0)) h18
  have h22 : r1 1 = 2 := e1.2.2.2 1 2 rfl
  have h24 : r2 1 ≠ 2 := exclude (Ne.symm (e2.1 1)) h22
  have h25 : r1 2 = 0 := e1.2.2.2 2 0 rfl
  have h27 : r2 2 ≠ 0 := exclude (Ne.symm (e2.1 2)) h25
  have h28 : r1 3 = 2 := e1.2.2.2 3 2 rfl
  have h30 : r2 3 ≠ 2 := exclude (Ne.symm (e2.1 3)) h28
  have h31 : r1 4 = 0 := e1.2.2.2 4 0 rfl
  have h33 : r2 4 ≠ 0 := exclude (Ne.symm (e2.1 4)) h31
  have h34 : r1 5 = 2 := e1.2.2.2 5 2 rfl
  have h36 : r2 5 ≠ 2 := exclude (Ne.symm (e2.1 5)) h34
  have h37 : r1 6 = 0 := e1.2.2.2 6 0 rfl
  have h39 : r2 6 ≠ 0 := exclude (Ne.symm (e2.1 6)) h37
  have h40 : r1 7 = 2 := e1.2.2.2 7 2 rfl
  have h42 : r2 7 ≠ 2 := exclude (Ne.symm (e2.1 7)) h40
  have h43 : r1 8 = 0 := e1.2.2.2 8 0 rfl
  have h45 : r2 8 ≠ 0 := exclude (Ne.symm (e2.1 8)) h43
  have h46 : r1 9 = 2 := e1.2.2.2 9 2 rfl
  have h48 : r2 9 ≠ 2 := exclude (Ne.symm (e2.1 9)) h46
  have h49 : r1 10 = 0 := e1.2.2.2 10 0 rfl
  have h51 : r2 10 ≠ 0 := exclude (Ne.symm (e2.1 10)) h49
  have h52 : r1 11 = 2 := e1.2.2.2 11 2 rfl
  have h54 : r2 11 ≠ 2 := exclude (Ne.symm (e2.1 11)) h52
  have h55 : r1 12 = 0 := e1.2.2.2 12 0 rfl
  have h57 : r2 12 ≠ 0 := exclude (Ne.symm (e2.1 12)) h55
  have h58 : r1 13 = 2 := e1.2.2.2 13 2 rfl
  have h60 : r2 13 ≠ 2 := exclude (Ne.symm (e2.1 13)) h58
  have h61 : r1 14 = 0 := e1.2.2.2 14 0 rfl
  have h63 : r2 14 ≠ 0 := exclude (Ne.symm (e2.1 14)) h61
  have h64 : r1 15 = 2 := e1.2.2.2 15 2 rfl
  have h66 : r2 15 ≠ 2 := exclude (Ne.symm (e2.1 15)) h64
  have h67 : r1 16 = 0 := e1.2.2.2 16 0 rfl
  have h69 : r2 16 ≠ 0 := exclude (Ne.symm (e2.1 16)) h67
  have h70 : r1 17 = 2 := e1.2.2.2 17 2 rfl
  have h72 : r2 17 ≠ 2 := exclude (Ne.symm (e2.1 17)) h70
  have h73 : r2 0 ≠ 1 := e2.2.2.1 0 (by decide)
  have h74 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
  have h75 : r3 0 = 2 := e3.2.2.2 0 2 rfl
  have h79 : r3 1 = 0 := e3.2.2.2 1 0 rfl
  have h82 : r3 2 = 2 := e3.2.2.2 2 2 rfl
  have h85 : r3 3 = 0 := e3.2.2.2 3 0 rfl
  have h88 : r3 4 = 2 := e3.2.2.2 4 2 rfl
  have h91 : r3 5 = 0 := e3.2.2.2 5 0 rfl
  have h94 : r3 6 = 2 := e3.2.2.2 6 2 rfl
  have h97 : r3 7 = 0 := e3.2.2.2 7 0 rfl
  have h100 : r3 8 = 2 := e3.2.2.2 8 2 rfl
  have h103 : r3 9 = 0 := e3.2.2.2 9 0 rfl
  have h106 : r3 10 = 2 := e3.2.2.2 10 2 rfl
  have h109 : r3 11 = 0 := e3.2.2.2 11 0 rfl
  have h112 : r3 12 = 2 := e3.2.2.2 12 2 rfl
  have h115 : r3 13 = 0 := e3.2.2.2 13 0 rfl
  have h118 : r3 14 = 2 := e3.2.2.2 14 2 rfl
  have h121 : r3 15 = 0 := e3.2.2.2 15 0 rfl
  have h124 : r3 16 = 2 := e3.2.2.2 16 2 rfl
  have h125 : r3 17 ≠ 2 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h124
  have h127 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
  have h128 : r4 0 = 0 := e4.2.2.2 0 0 rfl
  have h130 : r5 0 ≠ 0 := exclude (Ne.symm (e5.1 0)) h128
  have h131 : r4 1 = 2 := e4.2.2.2 1 2 rfl
  have h132 : r5 1 ≠ 2 := exclude (Ne.symm (e5.1 1)) h131
  have h133 : r4 2 = 0 := e4.2.2.2 2 0 rfl
  have h134 : r5 2 ≠ 0 := exclude (Ne.symm (e5.1 2)) h133
  have h135 : r4 3 = 2 := e4.2.2.2 3 2 rfl
  have h136 : r5 3 ≠ 2 := exclude (Ne.symm (e5.1 3)) h135
  have h137 : r4 4 = 0 := e4.2.2.2 4 0 rfl
  have h138 : r5 4 ≠ 0 := exclude (Ne.symm (e5.1 4)) h137
  have h139 : r4 5 = 2 := e4.2.2.2 5 2 rfl
  have h140 : r5 5 ≠ 2 := exclude (Ne.symm (e5.1 5)) h139
  have h141 : r4 6 = 0 := e4.2.2.2 6 0 rfl
  have h142 : r5 6 ≠ 0 := exclude (Ne.symm (e5.1 6)) h141
  have h143 : r4 7 = 2 := e4.2.2.2 7 2 rfl
  have h144 : r5 7 ≠ 2 := exclude (Ne.symm (e5.1 7)) h143
  have h145 : r4 8 = 0 := e4.2.2.2 8 0 rfl
  have h146 : r5 8 ≠ 0 := exclude (Ne.symm (e5.1 8)) h145
  have h147 : r4 9 = 2 := e4.2.2.2 9 2 rfl
  have h148 : r5 9 ≠ 2 := exclude (Ne.symm (e5.1 9)) h147
  have h149 : r4 10 = 0 := e4.2.2.2 10 0 rfl
  have h150 : r5 10 ≠ 0 := exclude (Ne.symm (e5.1 10)) h149
  have h151 : r4 11 = 2 := e4.2.2.2 11 2 rfl
  have h152 : r5 11 ≠ 2 := exclude (Ne.symm (e5.1 11)) h151
  have h153 : r4 12 = 0 := e4.2.2.2 12 0 rfl
  have h154 : r5 12 ≠ 0 := exclude (Ne.symm (e5.1 12)) h153
  have h155 : r4 13 = 2 := e4.2.2.2 13 2 rfl
  have h156 : r5 13 ≠ 2 := exclude (Ne.symm (e5.1 13)) h155
  have h157 : r4 14 = 0 := e4.2.2.2 14 0 rfl
  have h158 : r5 14 ≠ 0 := exclude (Ne.symm (e5.1 14)) h157
  have h159 : r4 15 = 2 := e4.2.2.2 15 2 rfl
  have h160 : r5 15 ≠ 2 := exclude (Ne.symm (e5.1 15)) h159
  have h161 : r4 16 = 0 := e4.2.2.2 16 0 rfl
  have h162 : r4 17 ≠ 0 := exclude (Ne.symm (e4.2.1 16 17 rfl)) h161
  have h163 : r5 16 ≠ 0 := exclude (Ne.symm (e5.1 16)) h161
  have h164 : r4 17 ≠ 1 := e4.2.2.1 17 (by decide)
  have h165 : r5 0 ≠ 1 := e5.2.2.1 0 (by decide)
  have h166 : r5 17 ≠ 1 := e5.2.2.1 17 (by decide)
  have h167 : r6 0 = 2 := e6.2.2.2 0 2 rfl
  have h170 : r6 1 = 0 := e6.2.2.2 1 0 rfl
  have h173 : r6 2 = 2 := e6.2.2.2 2 2 rfl
  have h176 : r6 3 = 0 := e6.2.2.2 3 0 rfl
  have h179 : r6 4 = 2 := e6.2.2.2 4 2 rfl
  have h182 : r6 5 = 0 := e6.2.2.2 5 0 rfl
  have h185 : r6 6 = 2 := e6.2.2.2 6 2 rfl
  have h188 : r6 7 = 0 := e6.2.2.2 7 0 rfl
  have h191 : r6 8 = 2 := e6.2.2.2 8 2 rfl
  have h194 : r6 9 = 0 := e6.2.2.2 9 0 rfl
  have h197 : r6 10 = 2 := e6.2.2.2 10 2 rfl
  have h200 : r6 11 = 0 := e6.2.2.2 11 0 rfl
  have h203 : r6 12 = 2 := e6.2.2.2 12 2 rfl
  have h206 : r6 13 = 0 := e6.2.2.2 13 0 rfl
  have h209 : r6 14 = 2 := e6.2.2.2 14 2 rfl
  have h212 : r6 15 = 0 := e6.2.2.2 15 0 rfl
  have h215 : r6 16 = 2 := e6.2.2.2 16 2 rfl
  have h218 : r6 17 = 0 := e6.2.2.2 17 0 rfl
  have h273 : r2 0 ≠ 2 := exclude (e3.1 0) h75
  have h274 : r2 1 ≠ 0 := exclude (e3.1 1) h79
  have h275 : r2 2 ≠ 2 := exclude (e3.1 2) h82
  have h276 : r2 3 ≠ 0 := exclude (e3.1 3) h85
  have h277 : r2 4 ≠ 2 := exclude (e3.1 4) h88
  have h278 : r2 5 ≠ 0 := exclude (e3.1 5) h91
  have h279 : r2 6 ≠ 2 := exclude (e3.1 6) h94
  have h280 : r2 7 ≠ 0 := exclude (e3.1 7) h97
  have h281 : r2 8 ≠ 2 := exclude (e3.1 8) h100
  have h282 : r2 9 ≠ 0 := exclude (e3.1 9) h103
  have h283 : r2 10 ≠ 2 := exclude (e3.1 10) h106
  have h284 : r2 11 ≠ 0 := exclude (e3.1 11) h109
  have h285 : r2 12 ≠ 2 := exclude (e3.1 12) h112
  have h286 : r2 13 ≠ 0 := exclude (e3.1 13) h115
  have h287 : r2 14 ≠ 2 := exclude (e3.1 14) h118
  have h288 : r2 15 ≠ 0 := exclude (e3.1 15) h121
  have h289 : r2 16 ≠ 2 := exclude (e3.1 16) h124
  have h357 : r5 0 ≠ 2 := exclude (e6.1 0) h167
  have h358 : r5 1 ≠ 0 := exclude (e6.1 1) h170
  have h359 : r5 2 ≠ 2 := exclude (e6.1 2) h173
  have h360 : r5 3 ≠ 0 := exclude (e6.1 3) h176
  have h361 : r5 4 ≠ 2 := exclude (e6.1 4) h179
  have h362 : r5 5 ≠ 0 := exclude (e6.1 5) h182
  have h363 : r5 6 ≠ 2 := exclude (e6.1 6) h185
  have h364 : r5 7 ≠ 0 := exclude (e6.1 7) h188
  have h365 : r5 8 ≠ 2 := exclude (e6.1 8) h191
  have h366 : r5 9 ≠ 0 := exclude (e6.1 9) h194
  have h367 : r5 10 ≠ 2 := exclude (e6.1 10) h197
  have h368 : r5 11 ≠ 0 := exclude (e6.1 11) h200
  have h369 : r5 12 ≠ 2 := exclude (e6.1 12) h203
  have h370 : r5 13 ≠ 0 := exclude (e6.1 13) h206
  have h371 : r5 14 ≠ 2 := exclude (e6.1 14) h209
  have h372 : r5 15 ≠ 0 := exclude (e6.1 15) h212
  have h373 : r5 16 ≠ 2 := exclude (e6.1 16) h215
  have h374 : r5 17 ≠ 0 := exclude (e6.1 17) h218
  have h394 : r2 0 = 3 := only3 (r2 0) h21 h73 h273
  have h395 : r2 1 ≠ 3 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h394
  have h396 : r2 1 = 1 := only1 (r2 1) h274 h24 h395
  have h397 : r2 2 ≠ 1 := exclude (Ne.symm (e2.2.1 1 2 rfl)) h396
  have h398 : r2 2 = 3 := only3 (r2 2) h27 h397 h275
  have h399 : r2 3 ≠ 3 := exclude (Ne.symm (e2.2.1 2 3 rfl)) h398
  have h400 : r2 3 = 1 := only1 (r2 3) h276 h30 h399
  have h401 : r2 4 ≠ 1 := exclude (Ne.symm (e2.2.1 3 4 rfl)) h400
  have h402 : r2 4 = 3 := only3 (r2 4) h33 h401 h277
  have h403 : r2 5 ≠ 3 := exclude (Ne.symm (e2.2.1 4 5 rfl)) h402
  have h404 : r2 5 = 1 := only1 (r2 5) h278 h36 h403
  have h405 : r2 6 ≠ 1 := exclude (Ne.symm (e2.2.1 5 6 rfl)) h404
  have h406 : r2 6 = 3 := only3 (r2 6) h39 h405 h279
  have h407 : r2 7 ≠ 3 := exclude (Ne.symm (e2.2.1 6 7 rfl)) h406
  have h408 : r2 7 = 1 := only1 (r2 7) h280 h42 h407
  have h409 : r2 8 ≠ 1 := exclude (Ne.symm (e2.2.1 7 8 rfl)) h408
  have h410 : r2 8 = 3 := only3 (r2 8) h45 h409 h281
  have h411 : r2 9 ≠ 3 := exclude (Ne.symm (e2.2.1 8 9 rfl)) h410
  have h412 : r2 9 = 1 := only1 (r2 9) h282 h48 h411
  have h413 : r2 10 ≠ 1 := exclude (Ne.symm (e2.2.1 9 10 rfl)) h412
  have h414 : r2 10 = 3 := only3 (r2 10) h51 h413 h283
  have h415 : r2 11 ≠ 3 := exclude (Ne.symm (e2.2.1 10 11 rfl)) h414
  have h416 : r2 11 = 1 := only1 (r2 11) h284 h54 h415
  have h417 : r2 12 ≠ 1 := exclude (Ne.symm (e2.2.1 11 12 rfl)) h416
  have h418 : r2 12 = 3 := only3 (r2 12) h57 h417 h285
  have h419 : r2 13 ≠ 3 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h418
  have h420 : r2 13 = 1 := only1 (r2 13) h286 h60 h419
  have h421 : r2 14 ≠ 1 := exclude (Ne.symm (e2.2.1 13 14 rfl)) h420
  have h422 : r2 14 = 3 := only3 (r2 14) h63 h421 h287
  have h423 : r2 15 ≠ 3 := exclude (Ne.symm (e2.2.1 14 15 rfl)) h422
  have h424 : r2 15 = 1 := only1 (r2 15) h288 h66 h423
  have h425 : r2 16 ≠ 1 := exclude (Ne.symm (e2.2.1 15 16 rfl)) h424
  have h426 : r2 16 = 3 := only3 (r2 16) h69 h425 h289
  have h427 : r2 17 ≠ 3 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h426
  have h428 : r2 17 = 0 := only0 (r2 17) h74 h72 h427
  have h429 : r3 17 ≠ 0 := exclude (Ne.symm (e3.1 17)) h428
  have h430 : r3 17 = 3 := only3 (r3 17) h429 h127 h125
  have h431 : r4 17 ≠ 3 := exclude (Ne.symm (e4.1 17)) h430
  have h432 : r4 17 = 2 := only2 (r4 17) h162 h164 h431
  have h433 : r5 17 ≠ 2 := exclude (Ne.symm (e5.1 17)) h432
  have h434 : r5 0 = 3 := only3 (r5 0) h130 h165 h357
  have h435 : r5 1 ≠ 3 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h434
  have h436 : r5 1 = 1 := only1 (r5 1) h358 h132 h435
  have h437 : r5 2 ≠ 1 := exclude (Ne.symm (e5.2.1 1 2 rfl)) h436
  have h438 : r5 2 = 3 := only3 (r5 2) h134 h437 h359
  have h439 : r5 3 ≠ 3 := exclude (Ne.symm (e5.2.1 2 3 rfl)) h438
  have h440 : r5 3 = 1 := only1 (r5 3) h360 h136 h439
  have h441 : r5 4 ≠ 1 := exclude (Ne.symm (e5.2.1 3 4 rfl)) h440
  have h442 : r5 4 = 3 := only3 (r5 4) h138 h441 h361
  have h443 : r5 5 ≠ 3 := exclude (Ne.symm (e5.2.1 4 5 rfl)) h442
  have h444 : r5 5 = 1 := only1 (r5 5) h362 h140 h443
  have h445 : r5 6 ≠ 1 := exclude (Ne.symm (e5.2.1 5 6 rfl)) h444
  have h446 : r5 6 = 3 := only3 (r5 6) h142 h445 h363
  have h447 : r5 7 ≠ 3 := exclude (Ne.symm (e5.2.1 6 7 rfl)) h446
  have h448 : r5 7 = 1 := only1 (r5 7) h364 h144 h447
  have h449 : r5 8 ≠ 1 := exclude (Ne.symm (e5.2.1 7 8 rfl)) h448
  have h450 : r5 8 = 3 := only3 (r5 8) h146 h449 h365
  have h451 : r5 9 ≠ 3 := exclude (Ne.symm (e5.2.1 8 9 rfl)) h450
  have h452 : r5 9 = 1 := only1 (r5 9) h366 h148 h451
  have h453 : r5 10 ≠ 1 := exclude (Ne.symm (e5.2.1 9 10 rfl)) h452
  have h454 : r5 10 = 3 := only3 (r5 10) h150 h453 h367
  have h455 : r5 11 ≠ 3 := exclude (Ne.symm (e5.2.1 10 11 rfl)) h454
  have h456 : r5 11 = 1 := only1 (r5 11) h368 h152 h455
  have h457 : r5 12 ≠ 1 := exclude (Ne.symm (e5.2.1 11 12 rfl)) h456
  have h458 : r5 12 = 3 := only3 (r5 12) h154 h457 h369
  have h459 : r5 13 ≠ 3 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h458
  have h460 : r5 13 = 1 := only1 (r5 13) h370 h156 h459
  have h461 : r5 14 ≠ 1 := exclude (Ne.symm (e5.2.1 13 14 rfl)) h460
  have h462 : r5 14 = 3 := only3 (r5 14) h158 h461 h371
  have h463 : r5 15 ≠ 3 := exclude (Ne.symm (e5.2.1 14 15 rfl)) h462
  have h464 : r5 15 = 1 := only1 (r5 15) h372 h160 h463
  have h465 : r5 16 ≠ 1 := exclude (Ne.symm (e5.2.1 15 16 rfl)) h464
  have h466 : r5 16 = 3 := only3 (r5 16) h163 h465 h373
  have h467 : r5 17 ≠ 3 := exclude (Ne.symm (e5.2.1 16 17 rfl)) h466
  exact empty (r5 17) h374 h166 h433 h467

theorem realized : attained 18 2 7 70 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6]) [0, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    exact Fixed.done

end w18b2h7

namespace w18b3h7

-- 131313131313131313
def p0 : Pins 18 := pins 7148570837096025
def f0 (i : Fin 18) : List Nat :=
  ([[36650387595, 59556879836, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387596, 59556879835, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387640, 59556879815, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387656, 59556879799, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650388360, 59556879479, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650388616, 59556879223, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650399880, 59556874103, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650403976, 59556870007, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650584200, 59556788087, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650649736, 59556722551, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36653533320, 59555411831, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36654581896, 59554363255, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36700719240, 59533391735, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [36717496456, 59516614519, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [37455693960, 59181070199, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [37724129416, 58912634743, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [49535289480, 53543925623, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292],
    [53830256776, 49248958327, 9162596898, 52690454596, 48242063291, 6746939666, 47994605292]] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p1 : Pins 18 := pins 0
def f1 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 31313131313131313X
def p2 : Pins 18 := pins 893571354637003
def f2 (i : Fin 18) : List Nat :=
  ([[36650387592, 59556879838, 9162596899, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556879827, 9162596910, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556879847, 9162596882, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556879671, 9162597090, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556879991, 9162596642, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556877175, 9162597922, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556882295, 9162592802, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556837239, 9162613282, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556919159, 9162531362, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59556198263, 9162859042, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59557508983, 9163645474, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59545974647, 9166791202, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59566946167, 9145819682, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59382396791, 9363923490, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 59717941111, 8894161442, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 56765151095, 12383822370, 52690454596, 48242063291, 6746939666, 47994605292],
    [36650387592, 10594252663, 39227367970, 52690454596, 48242063291, 6746939666, 47994605292],
    []] : List (List Nat)).getD i.val []

-- 1212131313231212XX
def p3 : Pins 18 := pins 75963365168209
def f3 (i : Fin 18) : List Nat :=
  ([[36650387592, 14889219959, 60702204450, 14035748935, 38349430508, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748936, 38349430503, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748980, 38349430475, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748996, 38349430395, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035749700, 38349429947, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035747908, 38349429691, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035753028, 38349424571, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035732548, 38349420475, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035814468, 38349338555, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14036011076, 38349273019, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14034700356, 38349797307, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14039943236, 38347700155, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14086080580, 38326728635, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14102857796, 38242842555, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 14841055300, 37773080507, 6746939666, 47994605292],
    [36650387592, 14889219959, 60702204450, 6519556164, 48242063291, 6746939666, 47994605292],
    [],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXX3
def p4 : Pins 18 := pins 6755399441055744
def f4 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [36650387592, 14889219959, 60702204450, 35510585412, 61126965179, 6746939666, 47994605292]] : List (List Nat)).getD i.val []

-- 3X212X31X2313X23X1
def p5 : Pins 18 := pins 2366367263892099
def f5 (i : Fin 18) : List Nat :=
  ([[36650387592, 14889219959, 60702204450, 14035748932, 38349430498, 6746939675, 47994605292],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349430483, 6746939702, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349430331, 6746939794, 47994605100],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349427131, 6746941202, 47994605292],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349427643, 6746945810, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349387707, 6746824978, 47994605292],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38348945339, 6747398418, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748932, 38350845883, 6747988242, 47997751020],
    [36650387592, 14889219959, 60702204450, 14035748932, 38339311547, 6751133970, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748932, 38158956475, 6864380178, 47994605292],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 37907298235, 6545613074, 47994605292],
    [36650387592, 14889219959, 60702204450, 14035748932, 39652128699, 12115648786, 47994605292],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 39652128699, 53991579922, 47994605292]] : List (List Nat)).getD i.val []

-- 1X3.3X13X1..1X31X3
def p6 : Pins 18 := pins 6803846812938433
def f6 (i : Fin 18) : List Nat :=
  ([[36650387592, 14889219959, 60702204450, 14035748932, 38349430499, 6746939678, 47994605283],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349430499, 6746939678, 47994605256],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349427643, 6746942738, 47994603756],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349427643, 6746942738, 47994614508],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349469627, 6747005202, 47994556140],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38349469627, 6747005202, 47991787244],
    [],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38175733691, 6948266258, 47843610348],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 38175733691, 6948266258, 48195931884],
    [36650387592, 14889219959, 60702204450, 14035748932, 39652128699, 15336874258, 38330928876],
    [],
    [36650387592, 14889219959, 60702204450, 14035748932, 39652128699, 15336874258, 60879507180]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 18 3).can [p0, p1, p2, p3, p4, p5, p6] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, last⟩, stop⟩
  change r6 = w at last
  subst w
  have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
  have h3 : r1 0 ≠ 0 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : r0 1 = 2 := e0.2.2.2 1 2 rfl
  have h7 : r1 1 ≠ 2 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : r0 2 = 0 := e0.2.2.2 2 0 rfl
  have h11 : r1 2 ≠ 0 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : r0 3 = 2 := e0.2.2.2 3 2 rfl
  have h15 : r1 3 ≠ 2 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : r0 4 = 0 := e0.2.2.2 4 0 rfl
  have h19 : r1 4 ≠ 0 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : r0 5 = 2 := e0.2.2.2 5 2 rfl
  have h23 : r1 5 ≠ 2 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : r0 6 = 0 := e0.2.2.2 6 0 rfl
  have h27 : r1 6 ≠ 0 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : r0 7 = 2 := e0.2.2.2 7 2 rfl
  have h31 : r1 7 ≠ 2 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : r0 8 = 0 := e0.2.2.2 8 0 rfl
  have h35 : r1 8 ≠ 0 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : r0 9 = 2 := e0.2.2.2 9 2 rfl
  have h39 : r1 9 ≠ 2 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : r0 10 = 0 := e0.2.2.2 10 0 rfl
  have h43 : r1 10 ≠ 0 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : r0 11 = 2 := e0.2.2.2 11 2 rfl
  have h47 : r1 11 ≠ 2 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : r0 12 = 0 := e0.2.2.2 12 0 rfl
  have h51 : r1 12 ≠ 0 := exclude (Ne.symm (e1.1 12)) h48
  have h52 : r0 13 = 2 := e0.2.2.2 13 2 rfl
  have h55 : r1 13 ≠ 2 := exclude (Ne.symm (e1.1 13)) h52
  have h56 : r0 14 = 0 := e0.2.2.2 14 0 rfl
  have h59 : r1 14 ≠ 0 := exclude (Ne.symm (e1.1 14)) h56
  have h60 : r0 15 = 2 := e0.2.2.2 15 2 rfl
  have h63 : r1 15 ≠ 2 := exclude (Ne.symm (e1.1 15)) h60
  have h64 : r0 16 = 0 := e0.2.2.2 16 0 rfl
  have h67 : r1 16 ≠ 0 := exclude (Ne.symm (e1.1 16)) h64
  have h68 : r0 17 = 2 := e0.2.2.2 17 2 rfl
  have h70 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h68
  have h71 : r1 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
  have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
  have h77 : r2 1 = 0 := e2.2.2.2 1 0 rfl
  have h80 : r2 2 = 2 := e2.2.2.2 2 2 rfl
  have h83 : r2 3 = 0 := e2.2.2.2 3 0 rfl
  have h86 : r2 4 = 2 := e2.2.2.2 4 2 rfl
  have h89 : r2 5 = 0 := e2.2.2.2 5 0 rfl
  have h92 : r2 6 = 2 := e2.2.2.2 6 2 rfl
  have h95 : r2 7 = 0 := e2.2.2.2 7 0 rfl
  have h98 : r2 8 = 2 := e2.2.2.2 8 2 rfl
  have h101 : r2 9 = 0 := e2.2.2.2 9 0 rfl
  have h104 : r2 10 = 2 := e2.2.2.2 10 2 rfl
  have h107 : r2 11 = 0 := e2.2.2.2 11 0 rfl
  have h110 : r2 12 = 2 := e2.2.2.2 12 2 rfl
  have h113 : r2 13 = 0 := e2.2.2.2 13 0 rfl
  have h116 : r2 14 = 2 := e2.2.2.2 14 2 rfl
  have h119 : r2 15 = 0 := e2.2.2.2 15 0 rfl
  have h122 : r2 16 = 2 := e2.2.2.2 16 2 rfl
  have h123 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h122
  have h124 : r3 16 ≠ 2 := exclude (Ne.symm (e3.1 16)) h122
  have h125 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
  have h126 : r3 0 = 0 := e3.2.2.2 0 0 rfl
  have h128 : r4 0 ≠ 0 := exclude (Ne.symm (e4.1 0)) h126
  have h129 : r3 1 = 1 := e3.2.2.2 1 1 rfl
  have h131 : r4 1 ≠ 1 := exclude (Ne.symm (e4.1 1)) h129
  have h132 : r3 2 = 0 := e3.2.2.2 2 0 rfl
  have h133 : r4 2 ≠ 0 := exclude (Ne.symm (e4.1 2)) h132
  have h134 : r3 3 = 1 := e3.2.2.2 3 1 rfl
  have h136 : r4 3 ≠ 1 := exclude (Ne.symm (e4.1 3)) h134
  have h137 : r3 4 = 0 := e3.2.2.2 4 0 rfl
  have h138 : r4 4 ≠ 0 := exclude (Ne.symm (e4.1 4)) h137
  have h139 : r3 5 = 2 := e3.2.2.2 5 2 rfl
  have h140 : r4 5 ≠ 2 := exclude (Ne.symm (e4.1 5)) h139
  have h141 : r3 6 = 0 := e3.2.2.2 6 0 rfl
  have h142 : r4 6 ≠ 0 := exclude (Ne.symm (e4.1 6)) h141
  have h143 : r3 7 = 2 := e3.2.2.2 7 2 rfl
  have h144 : r4 7 ≠ 2 := exclude (Ne.symm (e4.1 7)) h143
  have h145 : r3 8 = 0 := e3.2.2.2 8 0 rfl
  have h146 : r4 8 ≠ 0 := exclude (Ne.symm (e4.1 8)) h145
  have h147 : r3 9 = 2 := e3.2.2.2 9 2 rfl
  have h148 : r4 9 ≠ 2 := exclude (Ne.symm (e4.1 9)) h147
  have h149 : r3 10 = 1 := e3.2.2.2 10 1 rfl
  have h151 : r4 10 ≠ 1 := exclude (Ne.symm (e4.1 10)) h149
  have h152 : r3 11 = 2 := e3.2.2.2 11 2 rfl
  have h153 : r4 11 ≠ 2 := exclude (Ne.symm (e4.1 11)) h152
  have h154 : r3 12 = 0 := e3.2.2.2 12 0 rfl
  have h155 : r4 12 ≠ 0 := exclude (Ne.symm (e4.1 12)) h154
  have h156 : r3 13 = 1 := e3.2.2.2 13 1 rfl
  have h158 : r4 13 ≠ 1 := exclude (Ne.symm (e4.1 13)) h156
  have h159 : r3 14 = 0 := e3.2.2.2 14 0 rfl
  have h160 : r4 14 ≠ 0 := exclude (Ne.symm (e4.1 14)) h159
  have h161 : r3 15 = 1 := e3.2.2.2 15 1 rfl
  have h162 : r3 16 ≠ 1 := exclude (Ne.symm (e3.2.1 15 16 rfl)) h161
  have h163 : r4 15 ≠ 1 := exclude (Ne.symm (e4.1 15)) h161
  have h164 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
  have h165 : r4 0 ≠ 1 := e4.2.2.1 0 (by decide)
  have h166 : r4 17 = 2 := e4.2.2.2 17 2 rfl
  have h169 : r5 0 = 2 := e5.2.2.2 0 2 rfl
  have h171 : r5 1 ≠ 2 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h169
  have h173 : r5 2 = 1 := e5.2.2.2 2 1 rfl
  have h176 : r5 3 = 0 := e5.2.2.2 3 0 rfl
  have h179 : r5 4 = 1 := e5.2.2.2 4 1 rfl
  have h180 : r5 5 ≠ 1 := exclude (Ne.symm (e5.2.1 4 5 rfl)) h179
  have h182 : r5 6 = 2 := e5.2.2.2 6 2 rfl
  have h185 : r5 7 = 0 := e5.2.2.2 7 0 rfl
  have h186 : r5 8 ≠ 0 := exclude (Ne.symm (e5.2.1 7 8 rfl)) h185
  have h188 : r5 9 = 1 := e5.2.2.2 9 1 rfl
  have h191 : r5 10 = 2 := e5.2.2.2 10 2 rfl
  have h194 : r5 11 = 0 := e5.2.2.2 11 0 rfl
  have h197 : r5 12 = 2 := e5.2.2.2 12 2 rfl
  have h198 : r5 13 ≠ 2 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h197
  have h200 : r5 14 = 1 := e5.2.2.2 14 1 rfl
  have h203 : r5 15 = 2 := e5.2.2.2 15 2 rfl
  have h204 : r5 16 ≠ 2 := exclude (Ne.symm (e5.2.1 15 16 rfl)) h203
  have h206 : r5 17 = 0 := e5.2.2.2 17 0 rfl
  have h209 : r6 0 = 0 := e6.2.2.2 0 0 rfl
  have h211 : r6 1 ≠ 0 := exclude (Ne.symm (e6.2.1 0 1 rfl)) h209
  have h212 : r6 1 ≠ 1 := stop 1
  have h213 : r6 2 = 2 := e6.2.2.2 2 2 rfl
  have h216 : r6 4 = 2 := e6.2.2.2 4 2 rfl
  have h217 : r6 5 ≠ 2 := exclude (Ne.symm (e6.2.1 4 5 rfl)) h216
  have h218 : r6 5 ≠ 1 := stop 5
  have h219 : r6 6 = 0 := e6.2.2.2 6 0 rfl
  have h221 : r6 7 = 2 := e6.2.2.2 7 2 rfl
  have h223 : r6 8 ≠ 2 := exclude (Ne.symm (e6.2.1 7 8 rfl)) h221
  have h224 : r6 8 ≠ 1 := stop 8
  have h225 : r6 9 = 0 := e6.2.2.2 9 0 rfl
  have h229 : r6 12 = 0 := e6.2.2.2 12 0 rfl
  have h231 : r6 13 ≠ 0 := exclude (Ne.symm (e6.2.1 12 13 rfl)) h229
  have h232 : r6 13 ≠ 1 := stop 13
  have h233 : r6 14 = 2 := e6.2.2.2 14 2 rfl
  have h234 : r6 15 = 0 := e6.2.2.2 15 0 rfl
  have h236 : r6 16 ≠ 0 := exclude (Ne.symm (e6.2.1 15 16 rfl)) h234
  have h237 : r6 16 ≠ 1 := stop 16
  have h238 : r6 17 = 2 := e6.2.2.2 17 2 rfl
  have h259 : r1 0 ≠ 2 := exclude (e2.1 0) h73
  have h260 : r1 1 ≠ 0 := exclude (e2.1 1) h77
  have h261 : r1 2 ≠ 2 := exclude (e2.1 2) h80
  have h262 : r1 3 ≠ 0 := exclude (e2.1 3) h83
  have h263 : r1 4 ≠ 2 := exclude (e2.1 4) h86
  have h264 : r1 5 ≠ 0 := exclude (e2.1 5) h89
  have h265 : r1 6 ≠ 2 := exclude (e2.1 6) h92
  have h266 : r1 7 ≠ 0 := exclude (e2.1 7) h95
  have h267 : r1 8 ≠ 2 := exclude (e2.1 8) h98
  have h268 : r1 9 ≠ 0 := exclude (e2.1 9) h101
  have h269 : r1 10 ≠ 2 := exclude (e2.1 10) h104
  have h270 : r1 11 ≠ 0 := exclude (e2.1 11) h107
  have h271 : r1 12 ≠ 2 := exclude (e2.1 12) h110
  have h272 : r1 13 ≠ 0 := exclude (e2.1 13) h113
  have h273 : r1 14 ≠ 2 := exclude (e2.1 14) h116
  have h274 : r1 15 ≠ 0 := exclude (e2.1 15) h119
  have h275 : r1 16 ≠ 2 := exclude (e2.1 16) h122
  have h337 : r3 17 ≠ 2 := exclude (e4.1 17) h166
  have h338 : r4 0 ≠ 2 := exclude (e5.1 0) h169
  have h339 : r4 2 ≠ 1 := exclude (e5.1 2) h173
  have h340 : r4 3 ≠ 0 := exclude (e5.1 3) h176
  have h341 : r4 4 ≠ 1 := exclude (e5.1 4) h179
  have h342 : r4 6 ≠ 2 := exclude (e5.1 6) h182
  have h343 : r4 7 ≠ 0 := exclude (e5.1 7) h185
  have h344 : r4 9 ≠ 1 := exclude (e5.1 9) h188
  have h345 : r4 10 ≠ 2 := exclude (e5.1 10) h191
  have h346 : r4 11 ≠ 0 := exclude (e5.1 11) h194
  have h347 : r4 12 ≠ 2 := exclude (e5.1 12) h197
  have h348 : r4 14 ≠ 1 := exclude (e5.1 14) h200
  have h349 : r4 15 ≠ 2 := exclude (e5.1 15) h203
  have h350 : r4 16 ≠ 2 := exclude (e4.2.1 16 17 rfl) h166
  have h355 : r5 1 ≠ 1 := exclude (e5.2.1 1 2 rfl) h173
  have h363 : r5 5 ≠ 2 := exclude (e5.2.1 5 6 rfl) h182
  have h369 : r5 8 ≠ 1 := exclude (e5.2.1 8 9 rfl) h188
  have h379 : r5 13 ≠ 1 := exclude (e5.2.1 13 14 rfl) h200
  have h385 : r5 16 ≠ 0 := exclude (e5.2.1 16 17 rfl) h206
  have h388 : r6 1 ≠ 2 := exclude (e6.2.1 1 2 rfl) h213
  have h394 : r6 5 ≠ 0 := exclude (e6.2.1 5 6 rfl) h219
  have h397 : r6 8 ≠ 0 := exclude (e6.2.1 8 9 rfl) h225
  have h404 : r6 13 ≠ 2 := exclude (e6.2.1 13 14 rfl) h233
  have h408 : r6 16 ≠ 2 := exclude (e6.2.1 16 17 rfl) h238
  have h410 : r1 0 = 3 := only3 (r1 0) h3 h71 h259
  have h411 : r1 1 ≠ 3 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h410
  have h412 : r1 1 = 1 := only1 (r1 1) h260 h7 h411
  have h413 : r1 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h412
  have h414 : r1 2 = 3 := only3 (r1 2) h11 h413 h261
  have h415 : r1 3 ≠ 3 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h414
  have h416 : r1 3 = 1 := only1 (r1 3) h262 h15 h415
  have h417 : r1 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h416
  have h418 : r1 4 = 3 := only3 (r1 4) h19 h417 h263
  have h419 : r1 5 ≠ 3 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h418
  have h420 : r1 5 = 1 := only1 (r1 5) h264 h23 h419
  have h421 : r1 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h420
  have h422 : r1 6 = 3 := only3 (r1 6) h27 h421 h265
  have h423 : r1 7 ≠ 3 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h422
  have h424 : r1 7 = 1 := only1 (r1 7) h266 h31 h423
  have h425 : r1 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h424
  have h426 : r1 8 = 3 := only3 (r1 8) h35 h425 h267
  have h427 : r1 9 ≠ 3 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h426
  have h428 : r1 9 = 1 := only1 (r1 9) h268 h39 h427
  have h429 : r1 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h428
  have h430 : r1 10 = 3 := only3 (r1 10) h43 h429 h269
  have h431 : r1 11 ≠ 3 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h430
  have h432 : r1 11 = 1 := only1 (r1 11) h270 h47 h431
  have h433 : r1 12 ≠ 1 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h432
  have h434 : r1 12 = 3 := only3 (r1 12) h51 h433 h271
  have h435 : r1 13 ≠ 3 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h434
  have h436 : r1 13 = 1 := only1 (r1 13) h272 h55 h435
  have h437 : r1 14 ≠ 1 := exclude (Ne.symm (e1.2.1 13 14 rfl)) h436
  have h438 : r1 14 = 3 := only3 (r1 14) h59 h437 h273
  have h439 : r1 15 ≠ 3 := exclude (Ne.symm (e1.2.1 14 15 rfl)) h438
  have h440 : r1 15 = 1 := only1 (r1 15) h274 h63 h439
  have h441 : r1 16 ≠ 1 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h440
  have h442 : r1 16 = 3 := only3 (r1 16) h67 h441 h275
  have h443 : r1 17 ≠ 3 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h442
  have h444 : r1 17 = 0 := only0 (r1 17) h72 h70 h443
  have h445 : r2 17 ≠ 0 := exclude (Ne.symm (e2.1 17)) h444
  have h446 : r2 17 = 3 := only3 (r2 17) h445 h125 h123
  have h447 : r3 17 ≠ 3 := exclude (Ne.symm (e3.1 17)) h446
  have h448 : r3 17 = 0 := only0 (r3 17) h164 h337 h447
  have h449 : r4 0 = 3 := only3 (r4 0) h128 h165 h338
  have h450 : r4 1 ≠ 3 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h449
  have h451 : r6 1 = 3 := only3 (r6 1) h211 h212 h388
  have h452 : r6 5 = 3 := only3 (r6 5) h394 h218 h217
  have h453 : r6 8 = 3 := only3 (r6 8) h397 h224 h223
  have h454 : r6 13 = 3 := only3 (r6 13) h231 h232 h404
  have h455 : r6 16 = 3 := only3 (r6 16) h236 h237 h408
  have h456 : r3 16 ≠ 0 := exclude (e3.2.1 16 17 rfl) h448
  have h457 : r5 1 ≠ 3 := exclude (e6.1 1) h451
  have h458 : r5 5 ≠ 3 := exclude (e6.1 5) h452
  have h459 : r5 8 ≠ 3 := exclude (e6.1 8) h453
  have h460 : r5 13 ≠ 3 := exclude (e6.1 13) h454
  have h461 : r5 16 ≠ 3 := exclude (e6.1 16) h455
  have h462 : r3 16 = 3 := only3 (r3 16) h456 h162 h124
  have h463 : r4 16 ≠ 3 := exclude (Ne.symm (e4.1 16)) h462
  have h464 : r5 1 = 0 := only0 (r5 1) h355 h171 h457
  have h465 : r5 5 = 0 := only0 (r5 5) h180 h363 h458
  have h466 : r5 8 = 2 := only2 (r5 8) h186 h369 h459
  have h467 : r5 13 = 0 := only0 (r5 13) h379 h198 h460
  have h468 : r5 16 = 1 := only1 (r5 16) h385 h204 h461
  have h469 : r4 1 ≠ 0 := exclude (e5.1 1) h464
  have h470 : r4 5 ≠ 0 := exclude (e5.1 5) h465
  have h471 : r4 8 ≠ 2 := exclude (e5.1 8) h466
  have h472 : r4 13 ≠ 0 := exclude (e5.1 13) h467
  have h473 : r4 16 ≠ 1 := exclude (e5.1 16) h468
  have h474 : r4 1 = 2 := only2 (r4 1) h469 h131 h450
  have h475 : r4 2 ≠ 2 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h474
  have h476 : r4 2 = 3 := only3 (r4 2) h133 h339 h475
  have h477 : r4 3 ≠ 3 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h476
  have h478 : r4 3 = 2 := only2 (r4 3) h340 h136 h477
  have h479 : r4 4 ≠ 2 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h478
  have h480 : r4 4 = 3 := only3 (r4 4) h138 h341 h479
  have h481 : r4 5 ≠ 3 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h480
  have h482 : r4 5 = 1 := only1 (r4 5) h470 h140 h481
  have h483 : r4 6 ≠ 1 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h482
  have h484 : r4 6 = 3 := only3 (r4 6) h142 h483 h342
  have h485 : r4 7 ≠ 3 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h484
  have h486 : r4 7 = 1 := only1 (r4 7) h343 h144 h485
  have h487 : r4 8 ≠ 1 := exclude (Ne.symm (e4.2.1 7 8 rfl)) h486
  have h488 : r4 8 = 3 := only3 (r4 8) h146 h487 h471
  have h489 : r4 9 ≠ 3 := exclude (Ne.symm (e4.2.1 8 9 rfl)) h488
  have h490 : r4 9 = 0 := only0 (r4 9) h344 h148 h489
  have h491 : r4 10 ≠ 0 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h490
  have h492 : r4 10 = 3 := only3 (r4 10) h491 h151 h345
  have h493 : r4 11 ≠ 3 := exclude (Ne.symm (e4.2.1 10 11 rfl)) h492
  have h494 : r4 11 = 1 := only1 (r4 11) h346 h153 h493
  have h495 : r4 12 ≠ 1 := exclude (Ne.symm (e4.2.1 11 12 rfl)) h494
  have h496 : r4 12 = 3 := only3 (r4 12) h155 h495 h347
  have h497 : r4 13 ≠ 3 := exclude (Ne.symm (e4.2.1 12 13 rfl)) h496
  have h498 : r4 13 = 2 := only2 (r4 13) h472 h158 h497
  have h499 : r4 14 ≠ 2 := exclude (Ne.symm (e4.2.1 13 14 rfl)) h498
  have h500 : r4 14 = 3 := only3 (r4 14) h160 h348 h499
  have h501 : r4 15 ≠ 3 := exclude (Ne.symm (e4.2.1 14 15 rfl)) h500
  have h502 : r4 15 = 0 := only0 (r4 15) h163 h349 h501
  have h503 : r4 16 ≠ 0 := exclude (Ne.symm (e4.2.1 15 16 rfl)) h502
  exact empty (r4 16) h503 h473 h350 h463

theorem realized : attained 18 3 7 75 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6]) [0, 1, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    exact Fixed.done

end w18b3h7

namespace w15b2h9

-- 3X1X31X31X31X3.
def p0 : Pins 15 := pins 1661101715523
def f0 (i : Fin 15) : List Nat :=
  ([[992785099, 226891884, 611103430, 238426220, 613528262, 238606444, 613566150, 238608796, 596523835],
    [],
    [992784946, 226892004, 611103310, 238426340, 613528142, 238606564, 613566030, 238608868, 596523835],
    [],
    [992785294, 226892004, 611103310, 238426340, 613528142, 238606564, 613566030, 238608868, 596523835],
    [992775886, 226900068, 611095246, 238434404, 613520078, 238581860, 613598926, 238576484, 596561467],
    [],
    [992797390, 226900068, 611095246, 238434404, 613520078, 238581860, 613598926, 238576484, 596561467],
    [992195278, 227416164, 610579150, 236853348, 615625422, 236509284, 615663310, 236512100, 598969915],
    [],
    [993571534, 227416164, 610579150, 236853348, 615625422, 236509284, 615663310, 236512100, 598969915],
    [955036366, 126228580, 745321166, 104208484, 747745998, 104388708, 747783886, 104391524, 753110587],
    [],
    [573354702, 159783012, 745321166, 104208484, 747745998, 104388708, 747783886, 104391524, 753110587],
    []] : List (List Nat)).getD i.val []

-- 1X3X13X13X13XX1
def p1 : Pins 15 := pins 4424942588097
def f1 (i : Fin 15) : List Nat :=
  ([[992785102, 226891875, 611103430, 238426220, 613528262, 238606444, 613566150, 238608796, 596523835],
    [],
    [992785102, 226891956, 611103310, 238426340, 613528142, 238606564, 613566030, 238608868, 596523835],
    [],
    [992785102, 226892068, 611103310, 238426340, 613528142, 238606564, 613566030, 238608868, 596523835],
    [992785102, 226894948, 611095246, 238434404, 613520078, 238581860, 613598926, 238576484, 596561467],
    [],
    [992785102, 226904164, 611095246, 238434404, 613520078, 238581860, 613598926, 238576484, 596561467],
    [992785102, 227088484, 610579150, 236853348, 615625422, 236509284, 615663310, 236512100, 598969915],
    [],
    [992785102, 227678308, 610579150, 236853348, 615625422, 236509284, 615663310, 236512100, 598969915],
    [992785102, 105257060, 753709774, 104208484, 747745998, 104388708, 747783886, 104391524, 753110587],
    [],
    [],
    [187478734, 830871652, 745321166, 104208484, 747745998, 104388708, 747783886, 104391524, 753110587]] : List (List Nat)).getD i.val []

-- 3X1X31X31X3.1X3
def p2 : Pins 15 := pins 13266103349315
def f2 (i : Fin 15) : List Nat :=
  ([[992785102, 226891876, 611103435, 238426220, 613528262, 238606444, 613566150, 238608796, 596523835],
    [],
    [992785102, 226891876, 611103250, 238426340, 613528142, 238606564, 613566030, 238608868, 596523835],
    [],
    [992785102, 226891876, 611103118, 238426340, 613528142, 238606564, 613566030, 238608868, 596523835],
    [992785102, 226891876, 611092174, 238434404, 613520078, 238581860, 613598926, 238576484, 596561467],
    [],
    [992785102, 226891876, 611082958, 238434404, 613520078, 238581860, 613598926, 238576484, 596561467],
    [992785102, 226891876, 610382542, 236853348, 615625422, 236509284, 615663310, 236512100, 598969915],
    [],
    [992785102, 226891876, 618181326, 237377636, 615625422, 236509284, 615663310, 236512100, 598969915],
    [],
    [992785102, 75896932, 594326222, 104208484, 747745998, 104388708, 747783886, 104391524, 753110587],
    [],
    [992785102, 226891876, 946647758, 104208484, 747745998, 104388708, 747783886, 104391524, 753110587]] : List (List Nat)).getD i.val []

-- 1X3X13X13XX13X1
def p3 : Pins 15 := pins 4612847407297
def f3 (i : Fin 15) : List Nat :=
  ([[992785102, 226891876, 611103438, 238426211, 613528262, 238606444, 613566150, 238608796, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426292, 613528142, 238606564, 613566030, 238608868, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426404, 613528142, 238606564, 613566030, 238608868, 596523835],
    [992785102, 226891876, 611103438, 238429284, 613520078, 238581860, 613598926, 238576484, 596561467],
    [],
    [992785102, 226891876, 611103438, 238438500, 613520078, 238581860, 613598926, 238576484, 596561467],
    [992785102, 226891876, 611103438, 236525668, 615756494, 236509284, 615663310, 236512100, 598969915],
    [],
    [],
    [992785102, 226891876, 611103438, 247863396, 615625422, 236509284, 615663310, 236512100, 598969915],
    [992785102, 226891876, 611103438, 154540132, 747745998, 104388708, 747783886, 104391524, 753110587],
    [],
    [992785102, 226891876, 611103438, 842405988, 747745998, 104388708, 747783886, 104391524, 753110587]] : List (List Nat)).getD i.val []

-- 3X1X31X3.1X31X3
def p4 : Pins 15 := pins 13288769368131
def f4 (i : Fin 15) : List Nat :=
  ([[992785102, 226891876, 611103438, 238426212, 613528267, 238606444, 613566150, 238608796, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528082, 238606564, 613566030, 238608868, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613527950, 238606564, 613566030, 238608868, 596523835],
    [992785102, 226891876, 611103438, 238426212, 613517006, 238581860, 613598926, 238576484, 596561467],
    [],
    [992785102, 226891876, 611103438, 238426212, 613638862, 238590052, 613598926, 238576484, 596561467],
    [],
    [992785102, 226891876, 611103438, 236066916, 613266126, 236509284, 615663310, 236512100, 598969915],
    [],
    [992785102, 226891876, 611103438, 238426212, 610382542, 236509284, 615663310, 236512100, 598969915],
    [992785102, 226891876, 611103438, 238426212, 563196622, 104388708, 747783886, 104391524, 753110587],
    [],
    [992785102, 226891876, 611103438, 238426212, 949072590, 104388708, 747783886, 104391524, 753110587]] : List (List Nat)).getD i.val []

-- 1X3X13XX13X13X1
def p5 : Pins 15 := pins 4613214408897
def f5 (i : Fin 15) : List Nat :=
  ([[992785102, 226891876, 611103438, 238426212, 613528270, 238606435, 613566150, 238608796, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606516, 613566030, 238608868, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606628, 613566030, 238608868, 596523835],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238576740, 613600974, 238576484, 596561467],
    [],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238753892, 613598926, 238576484, 596561467],
    [992785102, 226891876, 611103438, 238426212, 613528270, 237295716, 615663310, 236512100, 598969915],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 239655012, 615663310, 236512100, 598969915],
    [992785102, 226891876, 611103438, 238426212, 613528270, 154720356, 747783886, 104391524, 753110587],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 842586212, 747783886, 104391524, 753110587]] : List (List Nat)).getD i.val []

-- 3X1X3.1X31X31X3
def p6 : Pins 15 := pins 13288813637699
def f6 (i : Fin 15) : List Nat :=
  ([[992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566155, 238608796, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613565970, 238608772, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613567886, 238608996, 596523835],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238569572, 613562062, 238576484, 596561467],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613517006, 238576484, 596561467],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 612779726, 236512100, 598969915],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 610420430, 236512100, 598969915],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 563234510, 104391524, 753110587],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 949110478, 104391524, 753110587]] : List (List Nat)).getD i.val []

-- 1XXXX13X13X13X1
def p7 : Pins 15 := pins 4613215125505
def f7 (i : Fin 15) : List Nat :=
  ([[992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238608787, 596523832],
    [],
    [],
    [],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238611556, 596521531],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238588772, 596561467],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238625636, 596414011],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 237298532, 598969915],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 239657828, 589532731],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 154723172, 753110587],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 842589028, 753110587]] : List (List Nat)).getD i.val []

-- .3X1XXXXXXXXXX3
def p8 : Pins 15 := pins 13194139533848
def f8 (i : Fin 15) : List Nat :=
  ([[],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238608820, 596523810],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238608676, 596523147],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [992785102, 226891876, 611103438, 238426212, 613528270, 238606436, 613566158, 238609252, 954437179]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 15 2).can [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, r8, e8, last⟩, stop⟩
  change r8 = w at last
  subst w
  have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
  have h2 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
  have h4 : r0 1 ≠ 1 := (init 1) ▸ Ne.symm (e0.1 1)
  have h5 : r0 2 = 0 := e0.2.2.2 2 0 rfl
  have h7 : r0 3 ≠ 0 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h5
  have h9 : r0 3 ≠ 1 := (init 3) ▸ Ne.symm (e0.1 3)
  have h10 : r0 4 = 2 := e0.2.2.2 4 2 rfl
  have h14 : r0 5 = 0 := e0.2.2.2 5 0 rfl
  have h16 : r0 6 ≠ 0 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h14
  have h18 : r0 6 ≠ 1 := (init 6) ▸ Ne.symm (e0.1 6)
  have h19 : r0 7 = 2 := e0.2.2.2 7 2 rfl
  have h23 : r0 8 = 0 := e0.2.2.2 8 0 rfl
  have h25 : r0 9 ≠ 0 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h23
  have h27 : r0 9 ≠ 1 := (init 9) ▸ Ne.symm (e0.1 9)
  have h28 : r0 10 = 2 := e0.2.2.2 10 2 rfl
  have h32 : r0 11 = 0 := e0.2.2.2 11 0 rfl
  have h34 : r0 12 ≠ 0 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h32
  have h36 : r0 12 ≠ 1 := (init 12) ▸ Ne.symm (e0.1 12)
  have h37 : r0 13 = 2 := e0.2.2.2 13 2 rfl
  have h40 : r1 13 ≠ 2 := exclude (Ne.symm (e1.1 13)) h37
  have h42 : r1 0 = 0 := e1.2.2.2 0 0 rfl
  have h44 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h42
  have h46 : r1 2 = 2 := e1.2.2.2 2 2 rfl
  have h47 : r1 3 ≠ 2 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h46
  have h49 : r1 4 = 0 := e1.2.2.2 4 0 rfl
  have h51 : r1 5 = 2 := e1.2.2.2 5 2 rfl
  have h52 : r1 6 ≠ 2 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h51
  have h54 : r1 7 = 0 := e1.2.2.2 7 0 rfl
  have h56 : r1 8 = 2 := e1.2.2.2 8 2 rfl
  have h57 : r1 9 ≠ 2 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h56
  have h59 : r1 10 = 0 := e1.2.2.2 10 0 rfl
  have h61 : r1 11 = 2 := e1.2.2.2 11 2 rfl
  have h62 : r1 12 ≠ 2 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h61
  have h64 : r1 14 = 0 := e1.2.2.2 14 0 rfl
  have h67 : r2 0 = 2 := e2.2.2.2 0 2 rfl
  have h69 : r2 1 ≠ 2 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h67
  have h71 : r2 2 = 0 := e2.2.2.2 2 0 rfl
  have h72 : r2 3 ≠ 0 := exclude (Ne.symm (e2.2.1 2 3 rfl)) h71
  have h74 : r2 4 = 2 := e2.2.2.2 4 2 rfl
  have h76 : r2 5 = 0 := e2.2.2.2 5 0 rfl
  have h77 : r2 6 ≠ 0 := exclude (Ne.symm (e2.2.1 5 6 rfl)) h76
  have h79 : r2 7 = 2 := e2.2.2.2 7 2 rfl
  have h81 : r2 8 = 0 := e2.2.2.2 8 0 rfl
  have h82 : r2 9 ≠ 0 := exclude (Ne.symm (e2.2.1 8 9 rfl)) h81
  have h84 : r2 10 = 2 := e2.2.2.2 10 2 rfl
  have h85 : r3 10 ≠ 2 := exclude (Ne.symm (e3.1 10)) h84
  have h86 : r2 12 = 0 := e2.2.2.2 12 0 rfl
  have h87 : r2 13 ≠ 0 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h86
  have h89 : r2 14 = 2 := e2.2.2.2 14 2 rfl
  have h92 : r3 0 = 0 := e3.2.2.2 0 0 rfl
  have h94 : r3 1 ≠ 0 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h92
  have h96 : r3 2 = 2 := e3.2.2.2 2 2 rfl
  have h97 : r3 3 ≠ 2 := exclude (Ne.symm (e3.2.1 2 3 rfl)) h96
  have h99 : r3 4 = 0 := e3.2.2.2 4 0 rfl
  have h101 : r3 5 = 2 := e3.2.2.2 5 2 rfl
  have h102 : r3 6 ≠ 2 := exclude (Ne.symm (e3.2.1 5 6 rfl)) h101
  have h104 : r3 7 = 0 := e3.2.2.2 7 0 rfl
  have h106 : r3 8 = 2 := e3.2.2.2 8 2 rfl
  have h107 : r3 9 ≠ 2 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h106
  have h109 : r3 11 = 0 := e3.2.2.2 11 0 rfl
  have h111 : r3 12 = 2 := e3.2.2.2 12 2 rfl
  have h112 : r3 13 ≠ 2 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h111
  have h114 : r3 14 = 0 := e3.2.2.2 14 0 rfl
  have h117 : r4 0 = 2 := e4.2.2.2 0 2 rfl
  have h119 : r4 1 ≠ 2 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h117
  have h121 : r4 2 = 0 := e4.2.2.2 2 0 rfl
  have h122 : r4 3 ≠ 0 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h121
  have h124 : r4 4 = 2 := e4.2.2.2 4 2 rfl
  have h126 : r4 5 = 0 := e4.2.2.2 5 0 rfl
  have h127 : r4 6 ≠ 0 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h126
  have h129 : r4 7 = 2 := e4.2.2.2 7 2 rfl
  have h130 : r5 7 ≠ 2 := exclude (Ne.symm (e5.1 7)) h129
  have h131 : r4 9 = 0 := e4.2.2.2 9 0 rfl
  have h132 : r4 10 ≠ 0 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h131
  have h134 : r4 11 = 2 := e4.2.2.2 11 2 rfl
  have h136 : r4 12 = 0 := e4.2.2.2 12 0 rfl
  have h137 : r4 13 ≠ 0 := exclude (Ne.symm (e4.2.1 12 13 rfl)) h136
  have h139 : r4 14 = 2 := e4.2.2.2 14 2 rfl
  have h142 : r5 0 = 0 := e5.2.2.2 0 0 rfl
  have h144 : r5 1 ≠ 0 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h142
  have h146 : r5 2 = 2 := e5.2.2.2 2 2 rfl
  have h147 : r5 3 ≠ 2 := exclude (Ne.symm (e5.2.1 2 3 rfl)) h146
  have h149 : r5 4 = 0 := e5.2.2.2 4 0 rfl
  have h151 : r5 5 = 2 := e5.2.2.2 5 2 rfl
  have h152 : r5 6 ≠ 2 := exclude (Ne.symm (e5.2.1 5 6 rfl)) h151
  have h154 : r5 8 = 0 := e5.2.2.2 8 0 rfl
  have h156 : r5 9 = 2 := e5.2.2.2 9 2 rfl
  have h157 : r5 10 ≠ 2 := exclude (Ne.symm (e5.2.1 9 10 rfl)) h156
  have h159 : r5 11 = 0 := e5.2.2.2 11 0 rfl
  have h161 : r5 12 = 2 := e5.2.2.2 12 2 rfl
  have h162 : r5 13 ≠ 2 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h161
  have h164 : r5 14 = 0 := e5.2.2.2 14 0 rfl
  have h167 : r6 0 = 2 := e6.2.2.2 0 2 rfl
  have h169 : r6 1 ≠ 2 := exclude (Ne.symm (e6.2.1 0 1 rfl)) h167
  have h171 : r6 2 = 0 := e6.2.2.2 2 0 rfl
  have h172 : r6 3 ≠ 0 := exclude (Ne.symm (e6.2.1 2 3 rfl)) h171
  have h173 : r7 2 ≠ 0 := exclude (Ne.symm (e7.1 2)) h171
  have h174 : r6 4 = 2 := e6.2.2.2 4 2 rfl
  have h175 : r7 4 ≠ 2 := exclude (Ne.symm (e7.1 4)) h174
  have h176 : r6 6 = 0 := e6.2.2.2 6 0 rfl
  have h177 : r6 7 ≠ 0 := exclude (Ne.symm (e6.2.1 6 7 rfl)) h176
  have h179 : r6 8 = 2 := e6.2.2.2 8 2 rfl
  have h181 : r6 9 = 0 := e6.2.2.2 9 0 rfl
  have h182 : r6 10 ≠ 0 := exclude (Ne.symm (e6.2.1 9 10 rfl)) h181
  have h184 : r6 11 = 2 := e6.2.2.2 11 2 rfl
  have h186 : r6 12 = 0 := e6.2.2.2 12 0 rfl
  have h187 : r6 13 ≠ 0 := exclude (Ne.symm (e6.2.1 12 13 rfl)) h186
  have h189 : r6 14 = 2 := e6.2.2.2 14 2 rfl
  have h192 : r7 0 = 0 := e7.2.2.2 0 0 rfl
  have h194 : r7 1 ≠ 0 := exclude (Ne.symm (e7.2.1 0 1 rfl)) h192
  have h196 : r7 5 = 0 := e7.2.2.2 5 0 rfl
  have h197 : r8 5 ≠ 0 := exclude (Ne.symm (e8.1 5)) h196
  have h198 : r7 6 = 2 := e7.2.2.2 6 2 rfl
  have h199 : r7 7 ≠ 2 := exclude (Ne.symm (e7.2.1 6 7 rfl)) h198
  have h200 : r8 6 ≠ 2 := exclude (Ne.symm (e8.1 6)) h198
  have h201 : r7 8 = 0 := e7.2.2.2 8 0 rfl
  have h202 : r8 8 ≠ 0 := exclude (Ne.symm (e8.1 8)) h201
  have h203 : r7 9 = 2 := e7.2.2.2 9 2 rfl
  have h204 : r7 10 ≠ 2 := exclude (Ne.symm (e7.2.1 9 10 rfl)) h203
  have h205 : r8 9 ≠ 2 := exclude (Ne.symm (e8.1 9)) h203
  have h206 : r7 11 = 0 := e7.2.2.2 11 0 rfl
  have h207 : r8 11 ≠ 0 := exclude (Ne.symm (e8.1 11)) h206
  have h208 : r7 12 = 2 := e7.2.2.2 12 2 rfl
  have h209 : r7 13 ≠ 2 := exclude (Ne.symm (e7.2.1 12 13 rfl)) h208
  have h210 : r8 12 ≠ 2 := exclude (Ne.symm (e8.1 12)) h208
  have h211 : r7 14 = 0 := e7.2.2.2 14 0 rfl
  have h215 : r8 1 = 2 := e8.2.2.2 1 2 rfl
  have h217 : r8 2 ≠ 2 := exclude (Ne.symm (e8.2.1 1 2 rfl)) h215
  have h218 : r8 2 ≠ 1 := stop 2
  have h219 : r8 3 = 0 := e8.2.2.2 3 0 rfl
  have h221 : r8 4 ≠ 0 := exclude (Ne.symm (e8.2.1 3 4 rfl)) h219
  have h222 : r8 4 ≠ 1 := stop 4
  have h223 : r8 5 ≠ 1 := stop 5
  have h224 : r8 6 ≠ 1 := stop 6
  have h225 : r8 7 ≠ 1 := stop 7
  have h226 : r8 8 ≠ 1 := stop 8
  have h227 : r8 9 ≠ 1 := stop 9
  have h228 : r8 10 ≠ 1 := stop 10
  have h229 : r8 11 ≠ 1 := stop 11
  have h230 : r8 12 ≠ 1 := stop 12
  have h231 : r8 13 ≠ 1 := stop 13
  have h232 : r8 14 = 2 := e8.2.2.2 14 2 rfl
  have h236 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h5
  have h239 : r0 3 ≠ 2 := exclude (e0.2.1 3 4 rfl) h10
  have h243 : r0 6 ≠ 2 := exclude (e0.2.1 6 7 rfl) h19
  have h247 : r0 9 ≠ 2 := exclude (e0.2.1 9 10 rfl) h28
  have h251 : r0 12 ≠ 2 := exclude (e0.2.1 12 13 rfl) h37
  have h256 : r1 1 ≠ 2 := exclude (e1.2.1 1 2 rfl) h46
  have h259 : r1 3 ≠ 0 := exclude (e1.2.1 3 4 rfl) h49
  have h264 : r1 6 ≠ 0 := exclude (e1.2.1 6 7 rfl) h54
  have h269 : r1 9 ≠ 0 := exclude (e1.2.1 9 10 rfl) h59
  have h274 : r1 12 ≠ 0 := exclude (e2.1 12) h86
  have h275 : r1 13 ≠ 0 := exclude (e1.2.1 13 14 rfl) h64
  have h279 : r2 1 ≠ 0 := exclude (e2.2.1 1 2 rfl) h71
  have h282 : r2 3 ≠ 2 := exclude (e2.2.1 3 4 rfl) h74
  have h287 : r2 6 ≠ 2 := exclude (e2.2.1 6 7 rfl) h79
  have h292 : r2 9 ≠ 2 := exclude (e2.2.1 9 10 rfl) h84
  have h299 : r2 13 ≠ 2 := exclude (e2.2.1 13 14 rfl) h89
  have h302 : r3 1 ≠ 2 := exclude (e3.2.1 1 2 rfl) h96
  have h305 : r3 3 ≠ 0 := exclude (e3.2.1 3 4 rfl) h99
  have h310 : r3 6 ≠ 0 := exclude (e3.2.1 6 7 rfl) h104
  have h315 : r3 9 ≠ 0 := exclude (e4.1 9) h131
  have h316 : r3 10 ≠ 0 := exclude (e3.2.1 10 11 rfl) h109
  have h322 : r3 13 ≠ 0 := exclude (e3.2.1 13 14 rfl) h114
  have h325 : r4 1 ≠ 0 := exclude (e4.2.1 1 2 rfl) h121
  have h328 : r4 3 ≠ 2 := exclude (e4.2.1 3 4 rfl) h124
  have h333 : r4 6 ≠ 2 := exclude (e4.2.1 6 7 rfl) h129
  have h340 : r4 10 ≠ 2 := exclude (e4.2.1 10 11 rfl) h134
  have h345 : r4 13 ≠ 2 := exclude (e4.2.1 13 14 rfl) h139
  have h348 : r5 1 ≠ 2 := exclude (e5.2.1 1 2 rfl) h146
  have h351 : r5 3 ≠ 0 := exclude (e5.2.1 3 4 rfl) h149
  have h356 : r5 6 ≠ 0 := exclude (e6.1 6) h176
  have h357 : r5 7 ≠ 0 := exclude (e5.2.1 7 8 rfl) h154
  have h363 : r5 10 ≠ 0 := exclude (e5.2.1 10 11 rfl) h159
  have h368 : r5 13 ≠ 0 := exclude (e5.2.1 13 14 rfl) h164
  have h371 : r6 1 ≠ 0 := exclude (e6.2.1 1 2 rfl) h171
  have h374 : r6 3 ≠ 2 := exclude (e6.2.1 3 4 rfl) h174
  have h381 : r6 7 ≠ 2 := exclude (e6.2.1 7 8 rfl) h179
  have h386 : r6 10 ≠ 2 := exclude (e6.2.1 10 11 rfl) h184
  have h391 : r6 13 ≠ 2 := exclude (e6.2.1 13 14 rfl) h189
  have h394 : r7 1 ≠ 2 := exclude (e8.1 1) h215
  have h395 : r7 3 ≠ 0 := exclude (e8.1 3) h219
  have h396 : r7 4 ≠ 0 := exclude (e7.2.1 4 5 rfl) h196
  have h402 : r7 7 ≠ 0 := exclude (e7.2.1 7 8 rfl) h201
  have h407 : r7 10 ≠ 0 := exclude (e7.2.1 10 11 rfl) h206
  have h412 : r7 13 ≠ 0 := exclude (e7.2.1 13 14 rfl) h211
  have h417 : r8 2 ≠ 0 := exclude (e8.2.1 2 3 rfl) h219
  have h420 : r8 13 ≠ 2 := exclude (e8.2.1 13 14 rfl) h232
  have h422 : r0 1 = 3 := only3 (r0 1) h236 h4 h2
  have h423 : r1 1 ≠ 3 := exclude (Ne.symm (e1.1 1)) h422
  have h424 : r0 3 = 3 := only3 (r0 3) h7 h9 h239
  have h425 : r1 3 ≠ 3 := exclude (Ne.symm (e1.1 3)) h424
  have h426 : r0 6 = 3 := only3 (r0 6) h16 h18 h243
  have h427 : r1 6 ≠ 3 := exclude (Ne.symm (e1.1 6)) h426
  have h428 : r0 9 = 3 := only3 (r0 9) h25 h27 h247
  have h429 : r1 9 ≠ 3 := exclude (Ne.symm (e1.1 9)) h428
  have h430 : r0 12 = 3 := only3 (r0 12) h34 h36 h251
  have h431 : r1 12 ≠ 3 := exclude (Ne.symm (e1.1 12)) h430
  have h433 : r1 1 = 1 := only1 (r1 1) h44 h256 h423
  have h434 : r2 1 ≠ 1 := exclude (Ne.symm (e2.1 1)) h433
  have h435 : r1 3 = 1 := only1 (r1 3) h259 h47 h425
  have h436 : r2 3 ≠ 1 := exclude (Ne.symm (e2.1 3)) h435
  have h437 : r1 6 = 1 := only1 (r1 6) h264 h52 h427
  have h438 : r2 6 ≠ 1 := exclude (Ne.symm (e2.1 6)) h437
  have h439 : r1 9 = 1 := only1 (r1 9) h269 h57 h429
  have h440 : r2 9 ≠ 1 := exclude (Ne.symm (e2.1 9)) h439
  have h441 : r1 12 = 1 := only1 (r1 12) h274 h62 h431
  have h442 : r1 13 ≠ 1 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h441
  have h443 : r1 13 = 3 := only3 (r1 13) h275 h442 h40
  have h444 : r2 13 ≠ 3 := exclude (Ne.symm (e2.1 13)) h443
  have h445 : r2 1 = 3 := only3 (r2 1) h279 h434 h69
  have h446 : r3 1 ≠ 3 := exclude (Ne.symm (e3.1 1)) h445
  have h447 : r2 3 = 3 := only3 (r2 3) h72 h436 h282
  have h448 : r3 3 ≠ 3 := exclude (Ne.symm (e3.1 3)) h447
  have h449 : r2 6 = 3 := only3 (r2 6) h77 h438 h287
  have h450 : r3 6 ≠ 3 := exclude (Ne.symm (e3.1 6)) h449
  have h451 : r2 9 = 3 := only3 (r2 9) h82 h440 h292
  have h452 : r3 9 ≠ 3 := exclude (Ne.symm (e3.1 9)) h451
  have h453 : r2 13 = 1 := only1 (r2 13) h87 h299 h444
  have h454 : r3 13 ≠ 1 := exclude (Ne.symm (e3.1 13)) h453
  have h455 : r3 1 = 1 := only1 (r3 1) h94 h302 h446
  have h456 : r4 1 ≠ 1 := exclude (Ne.symm (e4.1 1)) h455
  have h457 : r3 3 = 1 := only1 (r3 3) h305 h97 h448
  have h458 : r4 3 ≠ 1 := exclude (Ne.symm (e4.1 3)) h457
  have h459 : r3 6 = 1 := only1 (r3 6) h310 h102 h450
  have h460 : r4 6 ≠ 1 := exclude (Ne.symm (e4.1 6)) h459
  have h461 : r3 9 = 1 := only1 (r3 9) h315 h107 h452
  have h462 : r3 10 ≠ 1 := exclude (Ne.symm (e3.2.1 9 10 rfl)) h461
  have h463 : r3 10 = 3 := only3 (r3 10) h316 h462 h85
  have h464 : r4 10 ≠ 3 := exclude (Ne.symm (e4.1 10)) h463
  have h465 : r3 13 = 3 := only3 (r3 13) h322 h454 h112
  have h466 : r4 13 ≠ 3 := exclude (Ne.symm (e4.1 13)) h465
  have h467 : r4 1 = 3 := only3 (r4 1) h325 h456 h119
  have h468 : r5 1 ≠ 3 := exclude (Ne.symm (e5.1 1)) h467
  have h469 : r4 3 = 3 := only3 (r4 3) h122 h458 h328
  have h470 : r5 3 ≠ 3 := exclude (Ne.symm (e5.1 3)) h469
  have h471 : r4 6 = 3 := only3 (r4 6) h127 h460 h333
  have h472 : r5 6 ≠ 3 := exclude (Ne.symm (e5.1 6)) h471
  have h473 : r4 10 = 1 := only1 (r4 10) h132 h340 h464
  have h474 : r5 10 ≠ 1 := exclude (Ne.symm (e5.1 10)) h473
  have h475 : r4 13 = 1 := only1 (r4 13) h137 h345 h466
  have h476 : r5 13 ≠ 1 := exclude (Ne.symm (e5.1 13)) h475
  have h477 : r5 1 = 1 := only1 (r5 1) h144 h348 h468
  have h478 : r6 1 ≠ 1 := exclude (Ne.symm (e6.1 1)) h477
  have h479 : r5 3 = 1 := only1 (r5 3) h351 h147 h470
  have h480 : r6 3 ≠ 1 := exclude (Ne.symm (e6.1 3)) h479
  have h481 : r5 6 = 1 := only1 (r5 6) h356 h152 h472
  have h482 : r5 7 ≠ 1 := exclude (Ne.symm (e5.2.1 6 7 rfl)) h481
  have h483 : r5 7 = 3 := only3 (r5 7) h357 h482 h130
  have h484 : r6 7 ≠ 3 := exclude (Ne.symm (e6.1 7)) h483
  have h485 : r5 10 = 3 := only3 (r5 10) h363 h474 h157
  have h486 : r6 10 ≠ 3 := exclude (Ne.symm (e6.1 10)) h485
  have h487 : r5 13 = 3 := only3 (r5 13) h368 h476 h162
  have h488 : r6 13 ≠ 3 := exclude (Ne.symm (e6.1 13)) h487
  have h489 : r6 1 = 3 := only3 (r6 1) h371 h478 h169
  have h490 : r7 1 ≠ 3 := exclude (Ne.symm (e7.1 1)) h489
  have h491 : r6 3 = 3 := only3 (r6 3) h172 h480 h374
  have h492 : r7 3 ≠ 3 := exclude (Ne.symm (e7.1 3)) h491
  have h493 : r6 7 = 1 := only1 (r6 7) h177 h381 h484
  have h494 : r7 7 ≠ 1 := exclude (Ne.symm (e7.1 7)) h493
  have h495 : r6 10 = 1 := only1 (r6 10) h182 h386 h486
  have h496 : r7 10 ≠ 1 := exclude (Ne.symm (e7.1 10)) h495
  have h497 : r6 13 = 1 := only1 (r6 13) h187 h391 h488
  have h498 : r7 13 ≠ 1 := exclude (Ne.symm (e7.1 13)) h497
  have h499 : r7 1 = 1 := only1 (r7 1) h194 h394 h490
  have h500 : r7 2 ≠ 1 := exclude (Ne.symm (e7.2.1 1 2 rfl)) h499
  have h501 : r7 7 = 3 := only3 (r7 7) h402 h494 h199
  have h502 : r8 7 ≠ 3 := exclude (Ne.symm (e8.1 7)) h501
  have h503 : r7 10 = 3 := only3 (r7 10) h407 h496 h204
  have h504 : r8 10 ≠ 3 := exclude (Ne.symm (e8.1 10)) h503
  have h505 : r7 13 = 3 := only3 (r7 13) h412 h498 h209
  have h506 : r8 13 ≠ 3 := exclude (Ne.symm (e8.1 13)) h505
  have h508 : r8 2 = 3 := only3 (r8 2) h417 h218 h217
  have h509 : r8 13 = 0 := only0 (r8 13) h231 h420 h506
  have h510 : r7 2 ≠ 3 := exclude (e8.1 2) h508
  have h511 : r8 12 ≠ 0 := exclude (e8.2.1 12 13 rfl) h509
  have h512 : r7 2 = 2 := only2 (r7 2) h173 h500 h510
  have h513 : r7 3 ≠ 2 := exclude (Ne.symm (e7.2.1 2 3 rfl)) h512
  have h514 : r7 3 = 1 := only1 (r7 3) h395 h513 h492
  have h515 : r7 4 ≠ 1 := exclude (Ne.symm (e7.2.1 3 4 rfl)) h514
  have h516 : r7 4 = 3 := only3 (r7 4) h396 h515 h175
  have h517 : r8 4 ≠ 3 := exclude (Ne.symm (e8.1 4)) h516
  have h518 : r8 4 = 2 := only2 (r8 4) h221 h222 h517
  have h519 : r8 5 ≠ 2 := exclude (Ne.symm (e8.2.1 4 5 rfl)) h518
  have h520 : r8 5 = 3 := only3 (r8 5) h197 h223 h519
  have h521 : r8 6 ≠ 3 := exclude (Ne.symm (e8.2.1 5 6 rfl)) h520
  have h522 : r8 6 = 0 := only0 (r8 6) h224 h200 h521
  have h523 : r8 7 ≠ 0 := exclude (Ne.symm (e8.2.1 6 7 rfl)) h522
  have h524 : r8 7 = 2 := only2 (r8 7) h523 h225 h502
  have h525 : r8 8 ≠ 2 := exclude (Ne.symm (e8.2.1 7 8 rfl)) h524
  have h526 : r8 8 = 3 := only3 (r8 8) h202 h226 h525
  have h527 : r8 9 ≠ 3 := exclude (Ne.symm (e8.2.1 8 9 rfl)) h526
  have h528 : r8 9 = 0 := only0 (r8 9) h227 h205 h527
  have h529 : r8 10 ≠ 0 := exclude (Ne.symm (e8.2.1 9 10 rfl)) h528
  have h530 : r8 10 = 2 := only2 (r8 10) h529 h228 h504
  have h531 : r8 11 ≠ 2 := exclude (Ne.symm (e8.2.1 10 11 rfl)) h530
  have h532 : r8 11 = 3 := only3 (r8 11) h207 h229 h531
  have h533 : r8 12 ≠ 3 := exclude (Ne.symm (e8.2.1 11 12 rfl)) h532
  exact empty (r8 12) h511 h230 h210 h533

theorem realized : attained 15 2 9 74 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6, p7, p8]) [0, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    apply Fixed.step f7
    · decide +kernel
    apply Fixed.step f8
    · decide +kernel
    exact Fixed.done

end w15b2h9

namespace w15b3h9

-- 131313131313X1.
def p0 : Pins 15 := pins 577025447513
def f0 (i : Fin 15) : List Nat :=
  ([[864585867, 618520028, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585868, 618520027, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585912, 618520007, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585928, 618519991, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864586632, 618519671, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864586888, 618519415, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864598152, 618514295, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864602248, 618510199, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864782472, 618428279, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864848008, 618362743, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [867731592, 617052023, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [852002952, 657946487, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [],
    [143165576, 657946487, 845292066, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXX23
def p1 : Pins 15 := pins 14293651161088
def f1 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [864585864, 758609783, 878846498, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [596150408, 104298359, 744628770, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986]] : List (List Nat)).getD i.val []

-- 313131313132XXX
def p2 : Pins 15 := pins 20588573387
def f2 (i : Fin 15) : List Nat :=
  ([[864585864, 618520030, 845292067, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618520019, 845292070, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618520039, 845292050, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618519863, 845292130, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618520183, 845291810, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618517367, 845293090, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618522487, 845287970, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618477431, 845308450, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 618559351, 845226530, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 617838455, 845554210, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 619149175, 846340642, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 836903458, 186157192, 565409655, 996549154, 76056712, 595031927, 237117986],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 131313131321X31
def p3 : Pins 15 := pins 6058477459033
def f3 (i : Fin 15) : List Nat :=
  ([[864585864, 641169271, 862069282, 152602763, 583917020, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602756, 583917019, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602776, 583916999, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602696, 583916983, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152603016, 583916663, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152601736, 583916407, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152606856, 583911287, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152586376, 583907191, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152668296, 583825271, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152864904, 583759735, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 154699912, 584284023, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 144214152, 557021047, 996549154, 76056712, 595031927, 237117986],
    [],
    [864585864, 641169271, 945955362, 102271112, 565409655, 996549154, 76056712, 595031927, 237117986],
    [864585864, 641169271, 207757858, 991463560, 565409655, 996549154, 76056712, 595031927, 237117986]] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXX13
def p4 : Pins 15 := pins 13743895347200
def f4 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [864585864, 641169271, 862069282, 152602760, 615741303, 845554210, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 867399543, 778445346, 76056712, 595031927, 237117986]] : List (List Nat)).getD i.val []

-- 313131313232XXX
def p5 : Pins 15 := pins 20722791115
def f5 (i : Fin 15) : List Nat :=
  ([[864585864, 641169271, 862069282, 152602760, 583917022, 996549155, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583917011, 996549158, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583917031, 996549138, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583916855, 996549218, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583917175, 996548898, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583914359, 996550178, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583919479, 996545058, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583874423, 996565538, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583956343, 996614690, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 583497591, 996287010, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 585332599, 997597730, 76056712, 595031927, 237117986],
    [864585864, 641169271, 862069282, 152602760, 577992567, 958800418, 76056712, 595031927, 237117986],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 131313131313X21
def p6 : Pins 15 := pins 5524827772505
def f6 (i : Fin 15) : List Nat :=
  ([[864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388363, 568188380, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388356, 568188379, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388376, 568188359, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388296, 568188343, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388616, 568188023, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126387336, 568187767, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126392456, 568182647, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126371976, 568178551, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126453896, 568096631, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126650504, 568031095, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 127436936, 566720375, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 113805448, 595031927, 237117986],
    [],
    [864585864, 641169271, 862069282, 152602760, 598964087, 879108642, 159942792, 611809143, 237117986],
    [864585864, 641169271, 862069282, 152602760, 598964087, 241574434, 881363080, 595031927, 237117986]] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXX3
def p7 : Pins 15 := pins 13194139533312
def f7 (i : Fin 15) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 947353463, 237117986]] : List (List Nat)).getD i.val []

-- 3131313131313X1
def p8 : Pins 15 := pins 4616203580107
def f8 (i : Fin 15) : List Nat :=
  ([[864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568188382, 237117987],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568188371, 237117998],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568188391, 237118002],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568188215, 237118178],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568188535, 237118242],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568185719, 237121058],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568190839, 237122082],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568145783, 237167138],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568227703, 237183522],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 567506807, 237904418],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 568817527, 238166562],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 557283191, 249700898],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 746026871, 186786338],
    [],
    [864585864, 641169271, 862069282, 152602760, 598964087, 946217506, 126388360, 746026871, 841097762]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 15 3).can [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, r8, e8, last⟩, stop⟩
  change r8 = w at last
  subst w
  have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
  have h3 : r1 0 ≠ 0 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : r0 1 = 2 := e0.2.2.2 1 2 rfl
  have h7 : r1 1 ≠ 2 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : r0 2 = 0 := e0.2.2.2 2 0 rfl
  have h11 : r1 2 ≠ 0 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : r0 3 = 2 := e0.2.2.2 3 2 rfl
  have h15 : r1 3 ≠ 2 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : r0 4 = 0 := e0.2.2.2 4 0 rfl
  have h19 : r1 4 ≠ 0 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : r0 5 = 2 := e0.2.2.2 5 2 rfl
  have h23 : r1 5 ≠ 2 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : r0 6 = 0 := e0.2.2.2 6 0 rfl
  have h27 : r1 6 ≠ 0 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : r0 7 = 2 := e0.2.2.2 7 2 rfl
  have h31 : r1 7 ≠ 2 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : r0 8 = 0 := e0.2.2.2 8 0 rfl
  have h35 : r1 8 ≠ 0 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : r0 9 = 2 := e0.2.2.2 9 2 rfl
  have h39 : r1 9 ≠ 2 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : r0 10 = 0 := e0.2.2.2 10 0 rfl
  have h43 : r1 10 ≠ 0 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : r0 11 = 2 := e0.2.2.2 11 2 rfl
  have h46 : r0 12 ≠ 2 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h44
  have h47 : r1 11 ≠ 2 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : r0 12 ≠ 1 := (init 12) ▸ Ne.symm (e0.1 12)
  have h49 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h54 : r1 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h55 : r1 13 = 1 := e1.2.2.2 13 1 rfl
  have h57 : r2 13 ≠ 1 := exclude (Ne.symm (e2.1 13)) h55
  have h58 : r1 14 = 2 := e1.2.2.2 14 2 rfl
  have h59 : r2 14 ≠ 2 := exclude (Ne.symm (e2.1 14)) h58
  have h60 : r2 0 = 2 := e2.2.2.2 0 2 rfl
  have h64 : r2 1 = 0 := e2.2.2.2 1 0 rfl
  have h67 : r2 2 = 2 := e2.2.2.2 2 2 rfl
  have h70 : r2 3 = 0 := e2.2.2.2 3 0 rfl
  have h73 : r2 4 = 2 := e2.2.2.2 4 2 rfl
  have h76 : r2 5 = 0 := e2.2.2.2 5 0 rfl
  have h79 : r2 6 = 2 := e2.2.2.2 6 2 rfl
  have h82 : r2 7 = 0 := e2.2.2.2 7 0 rfl
  have h85 : r2 8 = 2 := e2.2.2.2 8 2 rfl
  have h88 : r2 9 = 0 := e2.2.2.2 9 0 rfl
  have h91 : r2 10 = 2 := e2.2.2.2 10 2 rfl
  have h94 : r2 11 = 1 := e2.2.2.2 11 1 rfl
  have h95 : r2 12 ≠ 1 := exclude (Ne.symm (e2.2.1 11 12 rfl)) h94
  have h97 : r2 14 ≠ 1 := e2.2.2.1 14 (by decide)
  have h98 : r3 0 = 0 := e3.2.2.2 0 0 rfl
  have h100 : r4 0 ≠ 0 := exclude (Ne.symm (e4.1 0)) h98
  have h101 : r3 1 = 2 := e3.2.2.2 1 2 rfl
  have h102 : r4 1 ≠ 2 := exclude (Ne.symm (e4.1 1)) h101
  have h103 : r3 2 = 0 := e3.2.2.2 2 0 rfl
  have h104 : r4 2 ≠ 0 := exclude (Ne.symm (e4.1 2)) h103
  have h105 : r3 3 = 2 := e3.2.2.2 3 2 rfl
  have h106 : r4 3 ≠ 2 := exclude (Ne.symm (e4.1 3)) h105
  have h107 : r3 4 = 0 := e3.2.2.2 4 0 rfl
  have h108 : r4 4 ≠ 0 := exclude (Ne.symm (e4.1 4)) h107
  have h109 : r3 5 = 2 := e3.2.2.2 5 2 rfl
  have h110 : r4 5 ≠ 2 := exclude (Ne.symm (e4.1 5)) h109
  have h111 : r3 6 = 0 := e3.2.2.2 6 0 rfl
  have h112 : r4 6 ≠ 0 := exclude (Ne.symm (e4.1 6)) h111
  have h113 : r3 7 = 2 := e3.2.2.2 7 2 rfl
  have h114 : r4 7 ≠ 2 := exclude (Ne.symm (e4.1 7)) h113
  have h115 : r3 8 = 0 := e3.2.2.2 8 0 rfl
  have h116 : r4 8 ≠ 0 := exclude (Ne.symm (e4.1 8)) h115
  have h117 : r3 9 = 2 := e3.2.2.2 9 2 rfl
  have h118 : r4 9 ≠ 2 := exclude (Ne.symm (e4.1 9)) h117
  have h119 : r3 10 = 1 := e3.2.2.2 10 1 rfl
  have h120 : r4 10 ≠ 1 := exclude (Ne.symm (e4.1 10)) h119
  have h121 : r3 11 = 0 := e3.2.2.2 11 0 rfl
  have h122 : r3 12 ≠ 0 := exclude (Ne.symm (e3.2.1 11 12 rfl)) h121
  have h123 : r4 11 ≠ 0 := exclude (Ne.symm (e4.1 11)) h121
  have h124 : r3 13 = 2 := e3.2.2.2 13 2 rfl
  have h127 : r3 14 = 0 := e3.2.2.2 14 0 rfl
  have h130 : r4 0 ≠ 1 := e4.2.2.1 0 (by decide)
  have h131 : r4 13 = 0 := e4.2.2.2 13 0 rfl
  have h132 : r5 13 ≠ 0 := exclude (Ne.symm (e5.1 13)) h131
  have h133 : r4 14 = 2 := e4.2.2.2 14 2 rfl
  have h135 : r5 14 ≠ 2 := exclude (Ne.symm (e5.1 14)) h133
  have h136 : r5 0 = 2 := e5.2.2.2 0 2 rfl
  have h140 : r5 1 = 0 := e5.2.2.2 1 0 rfl
  have h143 : r5 2 = 2 := e5.2.2.2 2 2 rfl
  have h146 : r5 3 = 0 := e5.2.2.2 3 0 rfl
  have h149 : r5 4 = 2 := e5.2.2.2 4 2 rfl
  have h152 : r5 5 = 0 := e5.2.2.2 5 0 rfl
  have h155 : r5 6 = 2 := e5.2.2.2 6 2 rfl
  have h158 : r5 7 = 0 := e5.2.2.2 7 0 rfl
  have h161 : r5 8 = 2 := e5.2.2.2 8 2 rfl
  have h164 : r5 9 = 1 := e5.2.2.2 9 1 rfl
  have h167 : r5 10 = 2 := e5.2.2.2 10 2 rfl
  have h170 : r5 11 = 1 := e5.2.2.2 11 1 rfl
  have h171 : r5 12 ≠ 1 := exclude (Ne.symm (e5.2.1 11 12 rfl)) h170
  have h173 : r5 14 ≠ 1 := e5.2.2.1 14 (by decide)
  have h174 : r6 0 = 0 := e6.2.2.2 0 0 rfl
  have h176 : r7 0 ≠ 0 := exclude (Ne.symm (e7.1 0)) h174
  have h177 : r6 1 = 2 := e6.2.2.2 1 2 rfl
  have h178 : r7 1 ≠ 2 := exclude (Ne.symm (e7.1 1)) h177
  have h179 : r6 2 = 0 := e6.2.2.2 2 0 rfl
  have h180 : r7 2 ≠ 0 := exclude (Ne.symm (e7.1 2)) h179
  have h181 : r6 3 = 2 := e6.2.2.2 3 2 rfl
  have h182 : r7 3 ≠ 2 := exclude (Ne.symm (e7.1 3)) h181
  have h183 : r6 4 = 0 := e6.2.2.2 4 0 rfl
  have h184 : r7 4 ≠ 0 := exclude (Ne.symm (e7.1 4)) h183
  have h185 : r6 5 = 2 := e6.2.2.2 5 2 rfl
  have h186 : r7 5 ≠ 2 := exclude (Ne.symm (e7.1 5)) h185
  have h187 : r6 6 = 0 := e6.2.2.2 6 0 rfl
  have h188 : r7 6 ≠ 0 := exclude (Ne.symm (e7.1 6)) h187
  have h189 : r6 7 = 2 := e6.2.2.2 7 2 rfl
  have h190 : r7 7 ≠ 2 := exclude (Ne.symm (e7.1 7)) h189
  have h191 : r6 8 = 0 := e6.2.2.2 8 0 rfl
  have h193 : r7 8 ≠ 0 := exclude (Ne.symm (e7.1 8)) h191
  have h194 : r6 9 = 2 := e6.2.2.2 9 2 rfl
  have h195 : r7 9 ≠ 2 := exclude (Ne.symm (e7.1 9)) h194
  have h196 : r6 10 = 0 := e6.2.2.2 10 0 rfl
  have h198 : r7 10 ≠ 0 := exclude (Ne.symm (e7.1 10)) h196
  have h199 : r6 11 = 2 := e6.2.2.2 11 2 rfl
  have h200 : r6 12 ≠ 2 := exclude (Ne.symm (e6.2.1 11 12 rfl)) h199
  have h201 : r7 11 ≠ 2 := exclude (Ne.symm (e7.1 11)) h199
  have h202 : r6 13 = 1 := e6.2.2.2 13 1 rfl
  have h204 : r7 13 ≠ 1 := exclude (Ne.symm (e7.1 13)) h202
  have h205 : r6 14 = 0 := e6.2.2.2 14 0 rfl
  have h207 : r7 0 ≠ 1 := e7.2.2.1 0 (by decide)
  have h208 : r7 14 = 2 := e7.2.2.2 14 2 rfl
  have h211 : r8 0 = 2 := e8.2.2.2 0 2 rfl
  have h214 : r8 1 = 0 := e8.2.2.2 1 0 rfl
  have h217 : r8 2 = 2 := e8.2.2.2 2 2 rfl
  have h220 : r8 3 = 0 := e8.2.2.2 3 0 rfl
  have h223 : r8 4 = 2 := e8.2.2.2 4 2 rfl
  have h226 : r8 5 = 0 := e8.2.2.2 5 0 rfl
  have h229 : r8 6 = 2 := e8.2.2.2 6 2 rfl
  have h232 : r8 7 = 0 := e8.2.2.2 7 0 rfl
  have h235 : r8 8 = 2 := e8.2.2.2 8 2 rfl
  have h238 : r8 9 = 0 := e8.2.2.2 9 0 rfl
  have h241 : r8 10 = 2 := e8.2.2.2 10 2 rfl
  have h244 : r8 11 = 0 := e8.2.2.2 11 0 rfl
  have h247 : r8 12 = 2 := e8.2.2.2 12 2 rfl
  have h249 : r8 13 ≠ 2 := exclude (Ne.symm (e8.2.1 12 13 rfl)) h247
  have h250 : r8 13 ≠ 1 := stop 13
  have h251 : r8 14 = 0 := e8.2.2.2 14 0 rfl
  have h266 : r0 12 ≠ 0 := exclude (e0.2.1 12 13 rfl) h49
  have h270 : r1 0 ≠ 2 := exclude (e2.1 0) h60
  have h271 : r1 1 ≠ 0 := exclude (e2.1 1) h64
  have h272 : r1 2 ≠ 2 := exclude (e2.1 2) h67
  have h273 : r1 3 ≠ 0 := exclude (e2.1 3) h70
  have h274 : r1 4 ≠ 2 := exclude (e2.1 4) h73
  have h275 : r1 5 ≠ 0 := exclude (e2.1 5) h76
  have h276 : r1 6 ≠ 2 := exclude (e2.1 6) h79
  have h277 : r1 7 ≠ 0 := exclude (e2.1 7) h82
  have h278 : r1 8 ≠ 2 := exclude (e2.1 8) h85
  have h279 : r1 9 ≠ 0 := exclude (e2.1 9) h88
  have h280 : r1 10 ≠ 2 := exclude (e2.1 10) h91
  have h281 : r1 11 ≠ 1 := exclude (e2.1 11) h94
  have h282 : r1 12 ≠ 1 := exclude (e1.2.1 12 13 rfl) h55
  have h311 : r2 13 ≠ 2 := exclude (e3.1 13) h124
  have h312 : r2 14 ≠ 0 := exclude (e3.1 14) h127
  have h336 : r3 12 ≠ 2 := exclude (e3.2.1 12 13 rfl) h124
  have h341 : r4 0 ≠ 2 := exclude (e5.1 0) h136
  have h342 : r4 1 ≠ 0 := exclude (e5.1 1) h140
  have h343 : r4 2 ≠ 2 := exclude (e5.1 2) h143
  have h344 : r4 3 ≠ 0 := exclude (e5.1 3) h146
  have h345 : r4 4 ≠ 2 := exclude (e5.1 4) h149
  have h346 : r4 5 ≠ 0 := exclude (e5.1 5) h152
  have h347 : r4 6 ≠ 2 := exclude (e5.1 6) h155
  have h348 : r4 7 ≠ 0 := exclude (e5.1 7) h158
  have h349 : r4 8 ≠ 2 := exclude (e5.1 8) h161
  have h350 : r4 9 ≠ 1 := exclude (e5.1 9) h164
  have h351 : r4 10 ≠ 2 := exclude (e5.1 10) h167
  have h352 : r4 11 ≠ 1 := exclude (e5.1 11) h170
  have h353 : r4 12 ≠ 0 := exclude (e4.2.1 12 13 rfl) h131
  have h381 : r5 13 ≠ 1 := exclude (e6.1 13) h202
  have h382 : r5 14 ≠ 0 := exclude (e6.1 14) h205
  have h404 : r6 12 ≠ 1 := exclude (e6.2.1 12 13 rfl) h202
  have h410 : r7 0 ≠ 2 := exclude (e8.1 0) h211
  have h411 : r7 1 ≠ 0 := exclude (e8.1 1) h214
  have h412 : r7 2 ≠ 2 := exclude (e8.1 2) h217
  have h413 : r7 3 ≠ 0 := exclude (e8.1 3) h220
  have h414 : r7 4 ≠ 2 := exclude (e8.1 4) h223
  have h415 : r7 5 ≠ 0 := exclude (e8.1 5) h226
  have h416 : r7 6 ≠ 2 := exclude (e8.1 6) h229
  have h417 : r7 7 ≠ 0 := exclude (e8.1 7) h232
  have h418 : r7 8 ≠ 2 := exclude (e8.1 8) h235
  have h419 : r7 9 ≠ 0 := exclude (e8.1 9) h238
  have h420 : r7 10 ≠ 2 := exclude (e8.1 10) h241
  have h421 : r7 11 ≠ 0 := exclude (e8.1 11) h244
  have h422 : r7 12 ≠ 2 := exclude (e8.1 12) h247
  have h423 : r7 13 ≠ 2 := exclude (e7.2.1 13 14 rfl) h208
  have h439 : r8 13 ≠ 0 := exclude (e8.2.1 13 14 rfl) h251
  have h441 : r0 12 = 3 := only3 (r0 12) h266 h48 h46
  have h442 : r1 12 ≠ 3 := exclude (Ne.symm (e1.1 12)) h441
  have h444 : r1 0 = 3 := only3 (r1 0) h3 h54 h270
  have h445 : r1 1 ≠ 3 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h444
  have h446 : r1 1 = 1 := only1 (r1 1) h271 h7 h445
  have h447 : r1 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h446
  have h448 : r1 2 = 3 := only3 (r1 2) h11 h447 h272
  have h449 : r1 3 ≠ 3 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h448
  have h450 : r1 3 = 1 := only1 (r1 3) h273 h15 h449
  have h451 : r1 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h450
  have h452 : r1 4 = 3 := only3 (r1 4) h19 h451 h274
  have h453 : r1 5 ≠ 3 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h452
  have h454 : r1 5 = 1 := only1 (r1 5) h275 h23 h453
  have h455 : r1 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h454
  have h456 : r1 6 = 3 := only3 (r1 6) h27 h455 h276
  have h457 : r1 7 ≠ 3 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h456
  have h458 : r1 7 = 1 := only1 (r1 7) h277 h31 h457
  have h459 : r1 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h458
  have h460 : r1 8 = 3 := only3 (r1 8) h35 h459 h278
  have h461 : r1 9 ≠ 3 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h460
  have h462 : r1 9 = 1 := only1 (r1 9) h279 h39 h461
  have h463 : r1 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h462
  have h464 : r1 10 = 3 := only3 (r1 10) h43 h463 h280
  have h465 : r1 11 ≠ 3 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h464
  have h466 : r1 11 = 0 := only0 (r1 11) h281 h47 h465
  have h467 : r1 12 ≠ 0 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h466
  have h468 : r1 12 = 2 := only2 (r1 12) h467 h282 h442
  have h469 : r2 12 ≠ 2 := exclude (Ne.symm (e2.1 12)) h468
  have h470 : r2 14 = 3 := only3 (r2 14) h312 h97 h59
  have h471 : r4 0 = 3 := only3 (r4 0) h100 h130 h341
  have h472 : r4 1 ≠ 3 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h471
  have h473 : r4 1 = 1 := only1 (r4 1) h342 h102 h472
  have h474 : r4 2 ≠ 1 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h473
  have h475 : r4 2 = 3 := only3 (r4 2) h104 h474 h343
  have h476 : r4 3 ≠ 3 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h475
  have h477 : r4 3 = 1 := only1 (r4 3) h344 h106 h476
  have h478 : r4 4 ≠ 1 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h477
  have h479 : r4 4 = 3 := only3 (r4 4) h108 h478 h345
  have h480 : r4 5 ≠ 3 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h479
  have h481 : r4 5 = 1 := only1 (r4 5) h346 h110 h480
  have h482 : r4 6 ≠ 1 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h481
  have h483 : r4 6 = 3 := only3 (r4 6) h112 h482 h347
  have h484 : r4 7 ≠ 3 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h483
  have h485 : r4 7 = 1 := only1 (r4 7) h348 h114 h484
  have h486 : r4 8 ≠ 1 := exclude (Ne.symm (e4.2.1 7 8 rfl)) h485
  have h487 : r4 8 = 3 := only3 (r4 8) h116 h486 h349
  have h488 : r4 9 ≠ 3 := exclude (Ne.symm (e4.2.1 8 9 rfl)) h487
  have h489 : r4 9 = 0 := only0 (r4 9) h350 h118 h488
  have h490 : r4 10 ≠ 0 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h489
  have h491 : r4 10 = 3 := only3 (r4 10) h490 h120 h351
  have h492 : r4 11 ≠ 3 := exclude (Ne.symm (e4.2.1 10 11 rfl)) h491
  have h493 : r4 11 = 2 := only2 (r4 11) h123 h352 h492
  have h494 : r4 12 ≠ 2 := exclude (Ne.symm (e4.2.1 11 12 rfl)) h493
  have h495 : r5 14 = 3 := only3 (r5 14) h382 h173 h135
  have h496 : r7 0 = 3 := only3 (r7 0) h176 h207 h410
  have h497 : r7 1 ≠ 3 := exclude (Ne.symm (e7.2.1 0 1 rfl)) h496
  have h498 : r7 1 = 1 := only1 (r7 1) h411 h178 h497
  have h499 : r7 2 ≠ 1 := exclude (Ne.symm (e7.2.1 1 2 rfl)) h498
  have h500 : r7 2 = 3 := only3 (r7 2) h180 h499 h412
  have h501 : r7 3 ≠ 3 := exclude (Ne.symm (e7.2.1 2 3 rfl)) h500
  have h502 : r7 3 = 1 := only1 (r7 3) h413 h182 h501
  have h503 : r7 4 ≠ 1 := exclude (Ne.symm (e7.2.1 3 4 rfl)) h502
  have h504 : r7 4 = 3 := only3 (r7 4) h184 h503 h414
  have h505 : r7 5 ≠ 3 := exclude (Ne.symm (e7.2.1 4 5 rfl)) h504
  have h506 : r7 5 = 1 := only1 (r7 5) h415 h186 h505
  have h507 : r7 6 ≠ 1 := exclude (Ne.symm (e7.2.1 5 6 rfl)) h506
  have h508 : r7 6 = 3 := only3 (r7 6) h188 h507 h416
  have h509 : r7 7 ≠ 3 := exclude (Ne.symm (e7.2.1 6 7 rfl)) h508
  have h510 : r7 7 = 1 := only1 (r7 7) h417 h190 h509
  have h511 : r7 8 ≠ 1 := exclude (Ne.symm (e7.2.1 7 8 rfl)) h510
  have h512 : r7 8 = 3 := only3 (r7 8) h193 h511 h418
  have h513 : r7 9 ≠ 3 := exclude (Ne.symm (e7.2.1 8 9 rfl)) h512
  have h514 : r7 9 = 1 := only1 (r7 9) h419 h195 h513
  have h515 : r7 10 ≠ 1 := exclude (Ne.symm (e7.2.1 9 10 rfl)) h514
  have h516 : r7 10 = 3 := only3 (r7 10) h198 h515 h420
  have h517 : r7 11 ≠ 3 := exclude (Ne.symm (e7.2.1 10 11 rfl)) h516
  have h518 : r7 11 = 1 := only1 (r7 11) h421 h201 h517
  have h519 : r7 12 ≠ 1 := exclude (Ne.symm (e7.2.1 11 12 rfl)) h518
  have h520 : r8 13 = 3 := only3 (r8 13) h439 h250 h249
  have h521 : r2 13 ≠ 3 := exclude (e2.2.1 13 14 rfl) h470
  have h522 : r5 13 ≠ 3 := exclude (e5.2.1 13 14 rfl) h495
  have h523 : r7 13 ≠ 3 := exclude (e8.1 13) h520
  have h524 : r2 13 = 0 := only0 (r2 13) h57 h311 h521
  have h525 : r5 13 = 2 := only2 (r5 13) h132 h381 h522
  have h526 : r7 13 = 0 := only0 (r7 13) h204 h423 h523
  have h527 : r2 12 ≠ 0 := exclude (e2.2.1 12 13 rfl) h524
  have h528 : r5 12 ≠ 2 := exclude (e5.2.1 12 13 rfl) h525
  have h529 : r7 12 ≠ 0 := exclude (e7.2.1 12 13 rfl) h526
  have h530 : r2 12 = 3 := only3 (r2 12) h527 h95 h469
  have h531 : r3 12 ≠ 3 := exclude (Ne.symm (e3.1 12)) h530
  have h532 : r3 12 = 1 := only1 (r3 12) h122 h336 h531
  have h533 : r4 12 ≠ 1 := exclude (Ne.symm (e4.1 12)) h532
  have h534 : r4 12 = 3 := only3 (r4 12) h353 h533 h494
  have h535 : r5 12 ≠ 3 := exclude (Ne.symm (e5.1 12)) h534
  have h536 : r5 12 = 0 := only0 (r5 12) h171 h528 h535
  have h537 : r6 12 ≠ 0 := exclude (Ne.symm (e6.1 12)) h536
  have h538 : r6 12 = 3 := only3 (r6 12) h537 h404 h200
  have h539 : r7 12 ≠ 3 := exclude (Ne.symm (e7.1 12)) h538
  exact empty (r7 12) h529 h519 h422 h539

theorem realized : attained 15 3 9 84 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6, p7, p8]) [0, 1, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    apply Fixed.step f7
    · decide +kernel
    apply Fixed.step f8
    · decide +kernel
    exact Fixed.done

end w15b3h9

namespace w18b3h9

-- 313131313131313131
def p0 : Pins 18 := pins 3145371168322251
def f0 (i : Fin 18) : List Nat :=
  ([[9162596899, 59556879838, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596910, 59556879827, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596914, 59556879847, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162597090, 59556879671, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162597154, 59556879991, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162599970, 59556877175, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162600994, 59556882295, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162646050, 59556837239, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162662434, 59556919159, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9163383330, 59556198263, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9163645474, 59557508983, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9175179810, 59545974647, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9179374114, 59566946167, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9363923490, 59382396791, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9431032354, 59717941111, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [12383822370, 56765151095, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [13457564194, 62133860215, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592]] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p1 : Pins 18 := pins 0
def f1 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 13131313131313131X
def p2 : Pins 18 := pins 393171396040281
def f2 (i : Fin 18) : List Nat :=
  ([[9162596898, 59556879836, 36650387595, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556879835, 36650387588, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556879815, 36650387608, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556879799, 36650387528, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556879479, 36650387848, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556879223, 36650386568, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556874103, 36650391688, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556870007, 36650371208, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556788087, 36650453128, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59556722551, 36650125448, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59555411831, 36651436168, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59554363255, 36646193288, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59533391735, 36667164808, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59516614519, 36583278728, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 59181070199, 36918823048, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 58912634743, 35576645768, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 36364056439, 6585616520, 60702204450, 14889219959, 36650387592, 60702204450, 14889219959, 36650387592],
    []] : List (List Nat)).getD i.val []

-- 31313131313131313X
def p3 : Pins 18 := pins 893571354637003
def f3 (i : Fin 18) : List Nat :=
  ([[9162596898, 49248958327, 53830256776, 9162596899, 59556879838, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596902, 59556879827, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596882, 59556879847, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596962, 59556879671, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596642, 59556879991, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162597922, 59556877175, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162592802, 59556882295, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162613282, 59556837239, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162531362, 59556919159, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162859042, 59556198263, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9161548322, 59557508983, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9166791202, 59545974647, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9145819682, 59566946167, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9229705762, 59382396791, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 8894161442, 59717941111, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 10236338722, 56765151095, 36650387592, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 4867629602, 62133860215, 36650387592, 60702204450, 14889219959, 36650387592],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p4 : Pins 18 := pins 0
def f4 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 13131313131313131X
def p5 : Pins 18 := pins 393171396040281
def f5 (i : Fin 18) : List Nat :=
  ([[9162596898, 49248958327, 53830256776, 9162596898, 59556879836, 36650387595, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556879835, 36650387588, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556879815, 36650387608, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556879799, 36650387528, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556879479, 36650387848, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556879223, 36650386568, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556874103, 36650391688, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556870007, 36650371208, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556788087, 36650453128, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59556722551, 36650125448, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59555411831, 36651436168, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59554363255, 36646193288, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59533391735, 36667164808, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59516614519, 36583278728, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 59181070199, 36918823048, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 58912634743, 35576645768, 60702204450, 14889219959, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 36364056439, 6585616520, 60702204450, 14889219959, 36650387592],
    []] : List (List Nat)).getD i.val []

-- 31313131313131313X
def p6 : Pins 18 := pins 893571354637003
def f6 (i : Fin 18) : List Nat :=
  ([[9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596899, 59556879838, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596902, 59556879827, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596882, 59556879847, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596962, 59556879671, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596642, 59556879991, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162597922, 59556877175, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162592802, 59556882295, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162613282, 59556837239, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162531362, 59556919159, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162859042, 59556198263, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9161548322, 59557508983, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9166791202, 59545974647, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9145819682, 59566946167, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9229705762, 59382396791, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 8894161442, 59717941111, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 10236338722, 56765151095, 36650387592],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 4867629602, 62133860215, 36650387592],
    []] : List (List Nat)).getD i.val []

-- XXXXXXXXXXXXXXXXXX
def p7 : Pins 18 := pins 0
def f7 (i : Fin 18) : List Nat :=
  ([[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []] : List (List Nat)).getD i.val []

-- 131313131313131313
def p8 : Pins 18 := pins 7148570837096025
def f8 (i : Fin 18) : List Nat :=
  ([[9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556879836, 36650387595],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556879835, 36650387596],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556879815, 36650387640],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556879799, 36650387656],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556879479, 36650388360],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556879223, 36650388616],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556874103, 36650399880],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556870007, 36650403976],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556788087, 36650584200],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59556722551, 36650649736],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59555411831, 36653533320],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59554363255, 36654581896],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59533391735, 36700719240],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59516614519, 36717496456],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 59181070199, 37455693960],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 58912634743, 37724129416],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 53543925623, 49535289480],
    [9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776, 9162596898, 49248958327, 53830256776]] : List (List Nat)).getD i.val []

theorem impossible : ¬ (rect 18 3).can [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
  rintro ⟨w, ⟨u, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, r8, e8, last⟩, stop⟩
  change r8 = w at last
  subst w
  have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
  have h3 : r1 0 ≠ 2 := exclude (Ne.symm (e1.1 0)) h0
  have h4 : r0 1 = 0 := e0.2.2.2 1 0 rfl
  have h7 : r1 1 ≠ 0 := exclude (Ne.symm (e1.1 1)) h4
  have h8 : r0 2 = 2 := e0.2.2.2 2 2 rfl
  have h11 : r1 2 ≠ 2 := exclude (Ne.symm (e1.1 2)) h8
  have h12 : r0 3 = 0 := e0.2.2.2 3 0 rfl
  have h15 : r1 3 ≠ 0 := exclude (Ne.symm (e1.1 3)) h12
  have h16 : r0 4 = 2 := e0.2.2.2 4 2 rfl
  have h19 : r1 4 ≠ 2 := exclude (Ne.symm (e1.1 4)) h16
  have h20 : r0 5 = 0 := e0.2.2.2 5 0 rfl
  have h23 : r1 5 ≠ 0 := exclude (Ne.symm (e1.1 5)) h20
  have h24 : r0 6 = 2 := e0.2.2.2 6 2 rfl
  have h27 : r1 6 ≠ 2 := exclude (Ne.symm (e1.1 6)) h24
  have h28 : r0 7 = 0 := e0.2.2.2 7 0 rfl
  have h31 : r1 7 ≠ 0 := exclude (Ne.symm (e1.1 7)) h28
  have h32 : r0 8 = 2 := e0.2.2.2 8 2 rfl
  have h35 : r1 8 ≠ 2 := exclude (Ne.symm (e1.1 8)) h32
  have h36 : r0 9 = 0 := e0.2.2.2 9 0 rfl
  have h39 : r1 9 ≠ 0 := exclude (Ne.symm (e1.1 9)) h36
  have h40 : r0 10 = 2 := e0.2.2.2 10 2 rfl
  have h43 : r1 10 ≠ 2 := exclude (Ne.symm (e1.1 10)) h40
  have h44 : r0 11 = 0 := e0.2.2.2 11 0 rfl
  have h47 : r1 11 ≠ 0 := exclude (Ne.symm (e1.1 11)) h44
  have h48 : r0 12 = 2 := e0.2.2.2 12 2 rfl
  have h51 : r1 12 ≠ 2 := exclude (Ne.symm (e1.1 12)) h48
  have h52 : r0 13 = 0 := e0.2.2.2 13 0 rfl
  have h55 : r1 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h52
  have h56 : r0 14 = 2 := e0.2.2.2 14 2 rfl
  have h59 : r1 14 ≠ 2 := exclude (Ne.symm (e1.1 14)) h56
  have h60 : r0 15 = 0 := e0.2.2.2 15 0 rfl
  have h63 : r1 15 ≠ 0 := exclude (Ne.symm (e1.1 15)) h60
  have h64 : r0 16 = 2 := e0.2.2.2 16 2 rfl
  have h67 : r1 16 ≠ 2 := exclude (Ne.symm (e1.1 16)) h64
  have h68 : r0 17 = 0 := e0.2.2.2 17 0 rfl
  have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.1 17)) h68
  have h71 : r1 0 ≠ 1 := e1.2.2.1 0 (by decide)
  have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
  have h73 : r2 0 = 0 := e2.2.2.2 0 0 rfl
  have h77 : r2 1 = 2 := e2.2.2.2 1 2 rfl
  have h80 : r2 2 = 0 := e2.2.2.2 2 0 rfl
  have h83 : r2 3 = 2 := e2.2.2.2 3 2 rfl
  have h86 : r2 4 = 0 := e2.2.2.2 4 0 rfl
  have h89 : r2 5 = 2 := e2.2.2.2 5 2 rfl
  have h92 : r2 6 = 0 := e2.2.2.2 6 0 rfl
  have h95 : r2 7 = 2 := e2.2.2.2 7 2 rfl
  have h98 : r2 8 = 0 := e2.2.2.2 8 0 rfl
  have h101 : r2 9 = 2 := e2.2.2.2 9 2 rfl
  have h104 : r2 10 = 0 := e2.2.2.2 10 0 rfl
  have h107 : r2 11 = 2 := e2.2.2.2 11 2 rfl
  have h110 : r2 12 = 0 := e2.2.2.2 12 0 rfl
  have h113 : r2 13 = 2 := e2.2.2.2 13 2 rfl
  have h116 : r2 14 = 0 := e2.2.2.2 14 0 rfl
  have h119 : r2 15 = 2 := e2.2.2.2 15 2 rfl
  have h122 : r2 16 = 0 := e2.2.2.2 16 0 rfl
  have h123 : r2 17 ≠ 0 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h122
  have h125 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
  have h126 : r3 0 = 2 := e3.2.2.2 0 2 rfl
  have h128 : r4 0 ≠ 2 := exclude (Ne.symm (e4.1 0)) h126
  have h129 : r3 1 = 0 := e3.2.2.2 1 0 rfl
  have h130 : r4 1 ≠ 0 := exclude (Ne.symm (e4.1 1)) h129
  have h131 : r3 2 = 2 := e3.2.2.2 2 2 rfl
  have h132 : r4 2 ≠ 2 := exclude (Ne.symm (e4.1 2)) h131
  have h133 : r3 3 = 0 := e3.2.2.2 3 0 rfl
  have h134 : r4 3 ≠ 0 := exclude (Ne.symm (e4.1 3)) h133
  have h135 : r3 4 = 2 := e3.2.2.2 4 2 rfl
  have h136 : r4 4 ≠ 2 := exclude (Ne.symm (e4.1 4)) h135
  have h137 : r3 5 = 0 := e3.2.2.2 5 0 rfl
  have h138 : r4 5 ≠ 0 := exclude (Ne.symm (e4.1 5)) h137
  have h139 : r3 6 = 2 := e3.2.2.2 6 2 rfl
  have h140 : r4 6 ≠ 2 := exclude (Ne.symm (e4.1 6)) h139
  have h141 : r3 7 = 0 := e3.2.2.2 7 0 rfl
  have h142 : r4 7 ≠ 0 := exclude (Ne.symm (e4.1 7)) h141
  have h143 : r3 8 = 2 := e3.2.2.2 8 2 rfl
  have h144 : r4 8 ≠ 2 := exclude (Ne.symm (e4.1 8)) h143
  have h145 : r3 9 = 0 := e3.2.2.2 9 0 rfl
  have h146 : r4 9 ≠ 0 := exclude (Ne.symm (e4.1 9)) h145
  have h147 : r3 10 = 2 := e3.2.2.2 10 2 rfl
  have h148 : r4 10 ≠ 2 := exclude (Ne.symm (e4.1 10)) h147
  have h149 : r3 11 = 0 := e3.2.2.2 11 0 rfl
  have h150 : r4 11 ≠ 0 := exclude (Ne.symm (e4.1 11)) h149
  have h151 : r3 12 = 2 := e3.2.2.2 12 2 rfl
  have h152 : r4 12 ≠ 2 := exclude (Ne.symm (e4.1 12)) h151
  have h153 : r3 13 = 0 := e3.2.2.2 13 0 rfl
  have h154 : r4 13 ≠ 0 := exclude (Ne.symm (e4.1 13)) h153
  have h155 : r3 14 = 2 := e3.2.2.2 14 2 rfl
  have h156 : r4 14 ≠ 2 := exclude (Ne.symm (e4.1 14)) h155
  have h157 : r3 15 = 0 := e3.2.2.2 15 0 rfl
  have h158 : r4 15 ≠ 0 := exclude (Ne.symm (e4.1 15)) h157
  have h159 : r3 16 = 2 := e3.2.2.2 16 2 rfl
  have h160 : r3 17 ≠ 2 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h159
  have h161 : r4 16 ≠ 2 := exclude (Ne.symm (e4.1 16)) h159
  have h162 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
  have h163 : r4 0 ≠ 1 := e4.2.2.1 0 (by decide)
  have h164 : r4 17 ≠ 1 := e4.2.2.1 17 (by decide)
  have h165 : r5 0 = 0 := e5.2.2.2 0 0 rfl
  have h169 : r5 1 = 2 := e5.2.2.2 1 2 rfl
  have h172 : r5 2 = 0 := e5.2.2.2 2 0 rfl
  have h175 : r5 3 = 2 := e5.2.2.2 3 2 rfl
  have h178 : r5 4 = 0 := e5.2.2.2 4 0 rfl
  have h181 : r5 5 = 2 := e5.2.2.2 5 2 rfl
  have h184 : r5 6 = 0 := e5.2.2.2 6 0 rfl
  have h187 : r5 7 = 2 := e5.2.2.2 7 2 rfl
  have h190 : r5 8 = 0 := e5.2.2.2 8 0 rfl
  have h193 : r5 9 = 2 := e5.2.2.2 9 2 rfl
  have h196 : r5 10 = 0 := e5.2.2.2 10 0 rfl
  have h199 : r5 11 = 2 := e5.2.2.2 11 2 rfl
  have h202 : r5 12 = 0 := e5.2.2.2 12 0 rfl
  have h205 : r5 13 = 2 := e5.2.2.2 13 2 rfl
  have h208 : r5 14 = 0 := e5.2.2.2 14 0 rfl
  have h211 : r5 15 = 2 := e5.2.2.2 15 2 rfl
  have h214 : r5 16 = 0 := e5.2.2.2 16 0 rfl
  have h215 : r5 17 ≠ 0 := exclude (Ne.symm (e5.2.1 16 17 rfl)) h214
  have h217 : r5 17 ≠ 1 := e5.2.2.1 17 (by decide)
  have h218 : r6 0 = 2 := e6.2.2.2 0 2 rfl
  have h220 : r7 0 ≠ 2 := exclude (Ne.symm (e7.1 0)) h218
  have h221 : r6 1 = 0 := e6.2.2.2 1 0 rfl
  have h222 : r7 1 ≠ 0 := exclude (Ne.symm (e7.1 1)) h221
  have h223 : r6 2 = 2 := e6.2.2.2 2 2 rfl
  have h224 : r7 2 ≠ 2 := exclude (Ne.symm (e7.1 2)) h223
  have h225 : r6 3 = 0 := e6.2.2.2 3 0 rfl
  have h226 : r7 3 ≠ 0 := exclude (Ne.symm (e7.1 3)) h225
  have h227 : r6 4 = 2 := e6.2.2.2 4 2 rfl
  have h228 : r7 4 ≠ 2 := exclude (Ne.symm (e7.1 4)) h227
  have h229 : r6 5 = 0 := e6.2.2.2 5 0 rfl
  have h230 : r7 5 ≠ 0 := exclude (Ne.symm (e7.1 5)) h229
  have h231 : r6 6 = 2 := e6.2.2.2 6 2 rfl
  have h232 : r7 6 ≠ 2 := exclude (Ne.symm (e7.1 6)) h231
  have h233 : r6 7 = 0 := e6.2.2.2 7 0 rfl
  have h234 : r7 7 ≠ 0 := exclude (Ne.symm (e7.1 7)) h233
  have h235 : r6 8 = 2 := e6.2.2.2 8 2 rfl
  have h236 : r7 8 ≠ 2 := exclude (Ne.symm (e7.1 8)) h235
  have h237 : r6 9 = 0 := e6.2.2.2 9 0 rfl
  have h238 : r7 9 ≠ 0 := exclude (Ne.symm (e7.1 9)) h237
  have h239 : r6 10 = 2 := e6.2.2.2 10 2 rfl
  have h240 : r7 10 ≠ 2 := exclude (Ne.symm (e7.1 10)) h239
  have h241 : r6 11 = 0 := e6.2.2.2 11 0 rfl
  have h242 : r7 11 ≠ 0 := exclude (Ne.symm (e7.1 11)) h241
  have h243 : r6 12 = 2 := e6.2.2.2 12 2 rfl
  have h244 : r7 12 ≠ 2 := exclude (Ne.symm (e7.1 12)) h243
  have h245 : r6 13 = 0 := e6.2.2.2 13 0 rfl
  have h246 : r7 13 ≠ 0 := exclude (Ne.symm (e7.1 13)) h245
  have h247 : r6 14 = 2 := e6.2.2.2 14 2 rfl
  have h248 : r7 14 ≠ 2 := exclude (Ne.symm (e7.1 14)) h247
  have h249 : r6 15 = 0 := e6.2.2.2 15 0 rfl
  have h250 : r7 15 ≠ 0 := exclude (Ne.symm (e7.1 15)) h249
  have h251 : r6 16 = 2 := e6.2.2.2 16 2 rfl
  have h252 : r6 17 ≠ 2 := exclude (Ne.symm (e6.2.1 16 17 rfl)) h251
  have h253 : r7 16 ≠ 2 := exclude (Ne.symm (e7.1 16)) h251
  have h254 : r6 17 ≠ 1 := e6.2.2.1 17 (by decide)
  have h255 : r7 0 ≠ 1 := e7.2.2.1 0 (by decide)
  have h256 : r7 17 ≠ 1 := e7.2.2.1 17 (by decide)
  have h257 : r8 0 = 0 := e8.2.2.2 0 0 rfl
  have h260 : r8 1 = 2 := e8.2.2.2 1 2 rfl
  have h263 : r8 2 = 0 := e8.2.2.2 2 0 rfl
  have h266 : r8 3 = 2 := e8.2.2.2 3 2 rfl
  have h269 : r8 4 = 0 := e8.2.2.2 4 0 rfl
  have h272 : r8 5 = 2 := e8.2.2.2 5 2 rfl
  have h275 : r8 6 = 0 := e8.2.2.2 6 0 rfl
  have h278 : r8 7 = 2 := e8.2.2.2 7 2 rfl
  have h281 : r8 8 = 0 := e8.2.2.2 8 0 rfl
  have h284 : r8 9 = 2 := e8.2.2.2 9 2 rfl
  have h287 : r8 10 = 0 := e8.2.2.2 10 0 rfl
  have h290 : r8 11 = 2 := e8.2.2.2 11 2 rfl
  have h293 : r8 12 = 0 := e8.2.2.2 12 0 rfl
  have h296 : r8 13 = 2 := e8.2.2.2 13 2 rfl
  have h299 : r8 14 = 0 := e8.2.2.2 14 0 rfl
  have h302 : r8 15 = 2 := e8.2.2.2 15 2 rfl
  have h305 : r8 16 = 0 := e8.2.2.2 16 0 rfl
  have h308 : r8 17 = 2 := e8.2.2.2 17 2 rfl
  have h329 : r1 0 ≠ 0 := exclude (e2.1 0) h73
  have h330 : r1 1 ≠ 2 := exclude (e2.1 1) h77
  have h331 : r1 2 ≠ 0 := exclude (e2.1 2) h80
  have h332 : r1 3 ≠ 2 := exclude (e2.1 3) h83
  have h333 : r1 4 ≠ 0 := exclude (e2.1 4) h86
  have h334 : r1 5 ≠ 2 := exclude (e2.1 5) h89
  have h335 : r1 6 ≠ 0 := exclude (e2.1 6) h92
  have h336 : r1 7 ≠ 2 := exclude (e2.1 7) h95
  have h337 : r1 8 ≠ 0 := exclude (e2.1 8) h98
  have h338 : r1 9 ≠ 2 := exclude (e2.1 9) h101
  have h339 : r1 10 ≠ 0 := exclude (e2.1 10) h104
  have h340 : r1 11 ≠ 2 := exclude (e2.1 11) h107
  have h341 : r1 12 ≠ 0 := exclude (e2.1 12) h110
  have h342 : r1 13 ≠ 2 := exclude (e2.1 13) h113
  have h343 : r1 14 ≠ 0 := exclude (e2.1 14) h116
  have h344 : r1 15 ≠ 2 := exclude (e2.1 15) h119
  have h345 : r1 16 ≠ 0 := exclude (e2.1 16) h122
  have h413 : r4 0 ≠ 0 := exclude (e5.1 0) h165
  have h414 : r4 1 ≠ 2 := exclude (e5.1 1) h169
  have h415 : r4 2 ≠ 0 := exclude (e5.1 2) h172
  have h416 : r4 3 ≠ 2 := exclude (e5.1 3) h175
  have h417 : r4 4 ≠ 0 := exclude (e5.1 4) h178
  have h418 : r4 5 ≠ 2 := exclude (e5.1 5) h181
  have h419 : r4 6 ≠ 0 := exclude (e5.1 6) h184
  have h420 : r4 7 ≠ 2 := exclude (e5.1 7) h187
  have h421 : r4 8 ≠ 0 := exclude (e5.1 8) h190
  have h422 : r4 9 ≠ 2 := exclude (e5.1 9) h193
  have h423 : r4 10 ≠ 0 := exclude (e5.1 10) h196
  have h424 : r4 11 ≠ 2 := exclude (e5.1 11) h199
  have h425 : r4 12 ≠ 0 := exclude (e5.1 12) h202
  have h426 : r4 13 ≠ 2 := exclude (e5.1 13) h205
  have h427 : r4 14 ≠ 0 := exclude (e5.1 14) h208
  have h428 : r4 15 ≠ 2 := exclude (e5.1 15) h211
  have h429 : r4 16 ≠ 0 := exclude (e5.1 16) h214
  have h497 : r7 0 ≠ 0 := exclude (e8.1 0) h257
  have h498 : r7 1 ≠ 2 := exclude (e8.1 1) h260
  have h499 : r7 2 ≠ 0 := exclude (e8.1 2) h263
  have h500 : r7 3 ≠ 2 := exclude (e8.1 3) h266
  have h501 : r7 4 ≠ 0 := exclude (e8.1 4) h269
  have h502 : r7 5 ≠ 2 := exclude (e8.1 5) h272
  have h503 : r7 6 ≠ 0 := exclude (e8.1 6) h275
  have h504 : r7 7 ≠ 2 := exclude (e8.1 7) h278
  have h505 : r7 8 ≠ 0 := exclude (e8.1 8) h281
  have h506 : r7 9 ≠ 2 := exclude (e8.1 9) h284
  have h507 : r7 10 ≠ 0 := exclude (e8.1 10) h287
  have h508 : r7 11 ≠ 2 := exclude (e8.1 11) h290
  have h509 : r7 12 ≠ 0 := exclude (e8.1 12) h293
  have h510 : r7 13 ≠ 2 := exclude (e8.1 13) h296
  have h511 : r7 14 ≠ 0 := exclude (e8.1 14) h299
  have h512 : r7 15 ≠ 2 := exclude (e8.1 15) h302
  have h513 : r7 16 ≠ 0 := exclude (e8.1 16) h305
  have h514 : r7 17 ≠ 2 := exclude (e8.1 17) h308
  have h534 : r1 0 = 3 := only3 (r1 0) h329 h71 h3
  have h535 : r1 1 ≠ 3 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h534
  have h536 : r1 1 = 1 := only1 (r1 1) h7 h330 h535
  have h537 : r1 2 ≠ 1 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h536
  have h538 : r1 2 = 3 := only3 (r1 2) h331 h537 h11
  have h539 : r1 3 ≠ 3 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h538
  have h540 : r1 3 = 1 := only1 (r1 3) h15 h332 h539
  have h541 : r1 4 ≠ 1 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h540
  have h542 : r1 4 = 3 := only3 (r1 4) h333 h541 h19
  have h543 : r1 5 ≠ 3 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h542
  have h544 : r1 5 = 1 := only1 (r1 5) h23 h334 h543
  have h545 : r1 6 ≠ 1 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h544
  have h546 : r1 6 = 3 := only3 (r1 6) h335 h545 h27
  have h547 : r1 7 ≠ 3 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h546
  have h548 : r1 7 = 1 := only1 (r1 7) h31 h336 h547
  have h549 : r1 8 ≠ 1 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h548
  have h550 : r1 8 = 3 := only3 (r1 8) h337 h549 h35
  have h551 : r1 9 ≠ 3 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h550
  have h552 : r1 9 = 1 := only1 (r1 9) h39 h338 h551
  have h553 : r1 10 ≠ 1 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h552
  have h554 : r1 10 = 3 := only3 (r1 10) h339 h553 h43
  have h555 : r1 11 ≠ 3 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h554
  have h556 : r1 11 = 1 := only1 (r1 11) h47 h340 h555
  have h557 : r1 12 ≠ 1 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h556
  have h558 : r1 12 = 3 := only3 (r1 12) h341 h557 h51
  have h559 : r1 13 ≠ 3 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h558
  have h560 : r1 13 = 1 := only1 (r1 13) h55 h342 h559
  have h561 : r1 14 ≠ 1 := exclude (Ne.symm (e1.2.1 13 14 rfl)) h560
  have h562 : r1 14 = 3 := only3 (r1 14) h343 h561 h59
  have h563 : r1 15 ≠ 3 := exclude (Ne.symm (e1.2.1 14 15 rfl)) h562
  have h564 : r1 15 = 1 := only1 (r1 15) h63 h344 h563
  have h565 : r1 16 ≠ 1 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h564
  have h566 : r1 16 = 3 := only3 (r1 16) h345 h565 h67
  have h567 : r1 17 ≠ 3 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h566
  have h568 : r1 17 = 2 := only2 (r1 17) h70 h72 h567
  have h569 : r2 17 ≠ 2 := exclude (Ne.symm (e2.1 17)) h568
  have h570 : r2 17 = 3 := only3 (r2 17) h123 h125 h569
  have h571 : r3 17 ≠ 3 := exclude (Ne.symm (e3.1 17)) h570
  have h572 : r3 17 = 0 := only0 (r3 17) h162 h160 h571
  have h573 : r4 17 ≠ 0 := exclude (Ne.symm (e4.1 17)) h572
  have h574 : r4 0 = 3 := only3 (r4 0) h413 h163 h128
  have h575 : r4 1 ≠ 3 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h574
  have h576 : r4 1 = 1 := only1 (r4 1) h130 h414 h575
  have h577 : r4 2 ≠ 1 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h576
  have h578 : r4 2 = 3 := only3 (r4 2) h415 h577 h132
  have h579 : r4 3 ≠ 3 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h578
  have h580 : r4 3 = 1 := only1 (r4 3) h134 h416 h579
  have h581 : r4 4 ≠ 1 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h580
  have h582 : r4 4 = 3 := only3 (r4 4) h417 h581 h136
  have h583 : r4 5 ≠ 3 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h582
  have h584 : r4 5 = 1 := only1 (r4 5) h138 h418 h583
  have h585 : r4 6 ≠ 1 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h584
  have h586 : r4 6 = 3 := only3 (r4 6) h419 h585 h140
  have h587 : r4 7 ≠ 3 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h586
  have h588 : r4 7 = 1 := only1 (r4 7) h142 h420 h587
  have h589 : r4 8 ≠ 1 := exclude (Ne.symm (e4.2.1 7 8 rfl)) h588
  have h590 : r4 8 = 3 := only3 (r4 8) h421 h589 h144
  have h591 : r4 9 ≠ 3 := exclude (Ne.symm (e4.2.1 8 9 rfl)) h590
  have h592 : r4 9 = 1 := only1 (r4 9) h146 h422 h591
  have h593 : r4 10 ≠ 1 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h592
  have h594 : r4 10 = 3 := only3 (r4 10) h423 h593 h148
  have h595 : r4 11 ≠ 3 := exclude (Ne.symm (e4.2.1 10 11 rfl)) h594
  have h596 : r4 11 = 1 := only1 (r4 11) h150 h424 h595
  have h597 : r4 12 ≠ 1 := exclude (Ne.symm (e4.2.1 11 12 rfl)) h596
  have h598 : r4 12 = 3 := only3 (r4 12) h425 h597 h152
  have h599 : r4 13 ≠ 3 := exclude (Ne.symm (e4.2.1 12 13 rfl)) h598
  have h600 : r4 13 = 1 := only1 (r4 13) h154 h426 h599
  have h601 : r4 14 ≠ 1 := exclude (Ne.symm (e4.2.1 13 14 rfl)) h600
  have h602 : r4 14 = 3 := only3 (r4 14) h427 h601 h156
  have h603 : r4 15 ≠ 3 := exclude (Ne.symm (e4.2.1 14 15 rfl)) h602
  have h604 : r4 15 = 1 := only1 (r4 15) h158 h428 h603
  have h605 : r4 16 ≠ 1 := exclude (Ne.symm (e4.2.1 15 16 rfl)) h604
  have h606 : r4 16 = 3 := only3 (r4 16) h429 h605 h161
  have h607 : r4 17 ≠ 3 := exclude (Ne.symm (e4.2.1 16 17 rfl)) h606
  have h608 : r4 17 = 2 := only2 (r4 17) h573 h164 h607
  have h609 : r5 17 ≠ 2 := exclude (Ne.symm (e5.1 17)) h608
  have h610 : r5 17 = 3 := only3 (r5 17) h215 h217 h609
  have h611 : r6 17 ≠ 3 := exclude (Ne.symm (e6.1 17)) h610
  have h612 : r6 17 = 0 := only0 (r6 17) h254 h252 h611
  have h613 : r7 17 ≠ 0 := exclude (Ne.symm (e7.1 17)) h612
  have h614 : r7 0 = 3 := only3 (r7 0) h497 h255 h220
  have h615 : r7 1 ≠ 3 := exclude (Ne.symm (e7.2.1 0 1 rfl)) h614
  have h616 : r7 1 = 1 := only1 (r7 1) h222 h498 h615
  have h617 : r7 2 ≠ 1 := exclude (Ne.symm (e7.2.1 1 2 rfl)) h616
  have h618 : r7 2 = 3 := only3 (r7 2) h499 h617 h224
  have h619 : r7 3 ≠ 3 := exclude (Ne.symm (e7.2.1 2 3 rfl)) h618
  have h620 : r7 3 = 1 := only1 (r7 3) h226 h500 h619
  have h621 : r7 4 ≠ 1 := exclude (Ne.symm (e7.2.1 3 4 rfl)) h620
  have h622 : r7 4 = 3 := only3 (r7 4) h501 h621 h228
  have h623 : r7 5 ≠ 3 := exclude (Ne.symm (e7.2.1 4 5 rfl)) h622
  have h624 : r7 5 = 1 := only1 (r7 5) h230 h502 h623
  have h625 : r7 6 ≠ 1 := exclude (Ne.symm (e7.2.1 5 6 rfl)) h624
  have h626 : r7 6 = 3 := only3 (r7 6) h503 h625 h232
  have h627 : r7 7 ≠ 3 := exclude (Ne.symm (e7.2.1 6 7 rfl)) h626
  have h628 : r7 7 = 1 := only1 (r7 7) h234 h504 h627
  have h629 : r7 8 ≠ 1 := exclude (Ne.symm (e7.2.1 7 8 rfl)) h628
  have h630 : r7 8 = 3 := only3 (r7 8) h505 h629 h236
  have h631 : r7 9 ≠ 3 := exclude (Ne.symm (e7.2.1 8 9 rfl)) h630
  have h632 : r7 9 = 1 := only1 (r7 9) h238 h506 h631
  have h633 : r7 10 ≠ 1 := exclude (Ne.symm (e7.2.1 9 10 rfl)) h632
  have h634 : r7 10 = 3 := only3 (r7 10) h507 h633 h240
  have h635 : r7 11 ≠ 3 := exclude (Ne.symm (e7.2.1 10 11 rfl)) h634
  have h636 : r7 11 = 1 := only1 (r7 11) h242 h508 h635
  have h637 : r7 12 ≠ 1 := exclude (Ne.symm (e7.2.1 11 12 rfl)) h636
  have h638 : r7 12 = 3 := only3 (r7 12) h509 h637 h244
  have h639 : r7 13 ≠ 3 := exclude (Ne.symm (e7.2.1 12 13 rfl)) h638
  have h640 : r7 13 = 1 := only1 (r7 13) h246 h510 h639
  have h641 : r7 14 ≠ 1 := exclude (Ne.symm (e7.2.1 13 14 rfl)) h640
  have h642 : r7 14 = 3 := only3 (r7 14) h511 h641 h248
  have h643 : r7 15 ≠ 3 := exclude (Ne.symm (e7.2.1 14 15 rfl)) h642
  have h644 : r7 15 = 1 := only1 (r7 15) h250 h512 h643
  have h645 : r7 16 ≠ 1 := exclude (Ne.symm (e7.2.1 15 16 rfl)) h644
  have h646 : r7 16 = 3 := only3 (r7 16) h513 h645 h253
  have h647 : r7 17 ≠ 3 := exclude (Ne.symm (e7.2.1 16 17 rfl)) h646
  exact empty (r7 17) h613 h256 h514 h647

theorem realized : attained 18 3 9 104 := by
  refine Fixed.witness (w := [p0, p1, p2, p3, p4, p5, p6, p7, p8]) [0, 2] rfl ?_ (by decide) ?_ impossible ?_
  · decide +kernel
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · apply Fixed.step f0
    · decide +kernel
    apply Fixed.step f1
    · decide +kernel
    apply Fixed.step f2
    · decide +kernel
    apply Fixed.step f3
    · decide +kernel
    apply Fixed.step f4
    · decide +kernel
    apply Fixed.step f5
    · decide +kernel
    apply Fixed.step f6
    · decide +kernel
    apply Fixed.step f7
    · decide +kernel
    apply Fixed.step f8
    · decide +kernel
    exact Fixed.done

end w18b3h9

end Strip.Short
