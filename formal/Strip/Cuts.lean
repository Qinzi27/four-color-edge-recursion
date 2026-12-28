import Strip.Blocks
import Strip.Return

/-!
# Verified nonextension cuts for six families of boards

Regenerate with formal/witness/cuts_lean.py. The subscripts of h refer
to the original archived deduction numbers. Actual row numbers start at 0
in each local task. Each return mask gives inequalities on the row above.
-/
namespace Strip.Cuts

open Grid ThreeRows

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace stairs15

def mask (w : Full 15) : Prop :=
  w 0 = 2 ∧
  w 1 = 3 ∧
  w 2 = 0 ∧
  w 3 = 3 ∧
  w 4 = 2 ∧
  w 5 = 0 ∧
  w 6 = 3 ∧
  w 7 = 2 ∧
  w 8 = 0 ∧
  w 9 = 3 ∧
  w 10 = 2 ∧
  w 11 = 0 ∧
  w 12 = 3 ∧
  w 13 = 2

theorem cut : Strip.Return.Cut (Grid.rect 15 2)
    Blocks.stairs15.a Blocks.stairs15.d Blocks.stairs15.z := by
  refine Strip.Return.Cut.forward mask ?_ ?_ ?_
  -- stairs15/A
  · rintro dst ⟨src, init, r0, e0, last⟩
    change r0 = dst at last
    subst dst
    have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
    have h2 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h3 : r0 1 ≠ 1 := exclude (Ne.symm (e0.1 1)) (init 1)
    have h4 : r0 2 = 0 := e0.2.2.2 2 0 rfl
    have h6 : r0 3 ≠ 0 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h4
    have h7 : r0 3 ≠ 1 := exclude (Ne.symm (e0.1 3)) (init 3)
    have h8 : r0 4 = 2 := e0.2.2.2 4 2 rfl
    have h11 : r0 5 = 0 := e0.2.2.2 5 0 rfl
    have h13 : r0 6 ≠ 0 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h11
    have h14 : r0 6 ≠ 1 := exclude (Ne.symm (e0.1 6)) (init 6)
    have h15 : r0 7 = 2 := e0.2.2.2 7 2 rfl
    have h18 : r0 8 = 0 := e0.2.2.2 8 0 rfl
    have h20 : r0 9 ≠ 0 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h18
    have h21 : r0 9 ≠ 1 := exclude (Ne.symm (e0.1 9)) (init 9)
    have h22 : r0 10 = 2 := e0.2.2.2 10 2 rfl
    have h25 : r0 11 = 0 := e0.2.2.2 11 0 rfl
    have h27 : r0 12 ≠ 0 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h25
    have h28 : r0 12 ≠ 1 := exclude (Ne.symm (e0.1 12)) (init 12)
    have h29 : r0 13 = 2 := e0.2.2.2 13 2 rfl
    have h35 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h4
    have h38 : r0 3 ≠ 2 := exclude (e0.2.1 3 4 rfl) h8
    have h42 : r0 6 ≠ 2 := exclude (e0.2.1 6 7 rfl) h15
    have h46 : r0 9 ≠ 2 := exclude (e0.2.1 9 10 rfl) h22
    have h50 : r0 12 ≠ 2 := exclude (e0.2.1 12 13 rfl) h29
    have h53 : r0 1 = 3 := only3 (r0 1) h35 h3 h2
    have h54 : r0 3 = 3 := only3 (r0 3) h6 h7 h38
    have h55 : r0 6 = 3 := only3 (r0 6) h13 h14 h42
    have h56 : r0 9 = 3 := only3 (r0 9) h20 h21 h46
    have h57 : r0 12 = 3 := only3 (r0 12) h27 h28 h50
    exact ⟨h0,
      h53,
      h4,
      h54,
      h8,
      h11,
      h55,
      h15,
      h18,
      h56,
      h22,
      h25,
      h57,
      h29⟩
  -- stairs15/D
  · rintro src dst known ⟨r0, e0, r1, e1, last⟩
    change r1 = dst at last
    subst dst
    have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
    have h3 : r0 1 ≠ 0 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h5 : r0 1 ≠ 3 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h6 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h8 : r0 3 ≠ 2 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h6
    have h10 : r0 3 ≠ 3 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h11 : r0 4 = 0 := e0.2.2.2 4 0 rfl
    have h15 : r0 5 = 2 := e0.2.2.2 5 2 rfl
    have h16 : r0 6 ≠ 2 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h15
    have h18 : r0 6 ≠ 3 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h19 : r0 7 = 0 := e0.2.2.2 7 0 rfl
    have h23 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h24 : r0 9 ≠ 2 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h23
    have h26 : r0 9 ≠ 3 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h27 : r0 10 = 0 := e0.2.2.2 10 0 rfl
    have h31 : r0 11 = 2 := e0.2.2.2 11 2 rfl
    have h32 : r0 12 ≠ 2 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h31
    have h34 : r0 12 ≠ 3 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h35 : r0 13 = 0 := e0.2.2.2 13 0 rfl
    have h40 : r1 0 = 2 := e1.2.2.2 0 2 rfl
    have h42 : r1 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h40
    have h43 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h44 : r1 3 ≠ 0 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h43
    have h45 : r1 4 = 2 := e1.2.2.2 4 2 rfl
    have h46 : r1 5 = 0 := e1.2.2.2 5 0 rfl
    have h47 : r1 6 ≠ 0 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h46
    have h48 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h49 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h50 : r1 9 ≠ 0 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h49
    have h51 : r1 10 = 2 := e1.2.2.2 10 2 rfl
    have h52 : r1 11 = 0 := e1.2.2.2 11 0 rfl
    have h53 : r1 12 ≠ 0 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h52
    have h54 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h58 : r0 1 ≠ 2 := exclude (e0.2.1 1 2 rfl) h6
    have h61 : r0 3 ≠ 0 := exclude (e0.2.1 3 4 rfl) h11
    have h66 : r0 6 ≠ 0 := exclude (e0.2.1 6 7 rfl) h19
    have h71 : r0 9 ≠ 0 := exclude (e0.2.1 9 10 rfl) h27
    have h76 : r0 12 ≠ 0 := exclude (e0.2.1 12 13 rfl) h35
    have h80 : r1 1 ≠ 0 := exclude (e1.2.1 1 2 rfl) h43
    have h83 : r1 3 ≠ 2 := exclude (e1.2.1 3 4 rfl) h45
    have h88 : r1 6 ≠ 2 := exclude (e1.2.1 6 7 rfl) h48
    have h93 : r1 9 ≠ 2 := exclude (e1.2.1 9 10 rfl) h51
    have h98 : r1 12 ≠ 2 := exclude (e1.2.1 12 13 rfl) h54
    have h101 : r0 1 = 1 := only1 (r0 1) h3 h58 h5
    have h102 : r1 1 ≠ 1 := exclude (Ne.symm (e1.1 1)) h101
    have h103 : r0 3 = 1 := only1 (r0 3) h61 h8 h10
    have h104 : r1 3 ≠ 1 := exclude (Ne.symm (e1.1 3)) h103
    have h105 : r0 6 = 1 := only1 (r0 6) h66 h16 h18
    have h106 : r1 6 ≠ 1 := exclude (Ne.symm (e1.1 6)) h105
    have h107 : r0 9 = 1 := only1 (r0 9) h71 h24 h26
    have h108 : r1 9 ≠ 1 := exclude (Ne.symm (e1.1 9)) h107
    have h109 : r0 12 = 1 := only1 (r0 12) h76 h32 h34
    have h110 : r1 12 ≠ 1 := exclude (Ne.symm (e1.1 12)) h109
    have h111 : r1 1 = 3 := only3 (r1 1) h80 h102 h42
    have h112 : r1 3 = 3 := only3 (r1 3) h44 h104 h83
    have h113 : r1 6 = 3 := only3 (r1 6) h47 h106 h88
    have h114 : r1 9 = 3 := only3 (r1 9) h50 h108 h93
    have h115 : r1 12 = 3 := only3 (r1 12) h53 h110 h98
    exact ⟨h40,
      h111,
      h43,
      h112,
      h45,
      h46,
      h113,
      h48,
      h49,
      h114,
      h51,
      h52,
      h115,
      h54⟩
  -- stairs15/DZ
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, r8, e8, r9, e9, last⟩ stop
    change r9 = dst at last
    subst dst
    have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
    have h3 : r0 1 ≠ 0 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h5 : r0 1 ≠ 3 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h6 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h8 : r0 3 ≠ 2 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h6
    have h10 : r0 3 ≠ 3 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h11 : r0 4 = 0 := e0.2.2.2 4 0 rfl
    have h15 : r0 5 = 2 := e0.2.2.2 5 2 rfl
    have h16 : r0 6 ≠ 2 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h15
    have h18 : r0 6 ≠ 3 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h19 : r0 7 = 0 := e0.2.2.2 7 0 rfl
    have h23 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h24 : r0 9 ≠ 2 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h23
    have h26 : r0 9 ≠ 3 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h27 : r0 10 = 0 := e0.2.2.2 10 0 rfl
    have h31 : r0 11 = 2 := e0.2.2.2 11 2 rfl
    have h32 : r0 12 ≠ 2 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h31
    have h34 : r0 12 ≠ 3 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h35 : r0 13 = 0 := e0.2.2.2 13 0 rfl
    have h40 : r1 0 = 2 := e1.2.2.2 0 2 rfl
    have h42 : r1 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h40
    have h44 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h45 : r1 3 ≠ 0 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h44
    have h47 : r1 4 = 2 := e1.2.2.2 4 2 rfl
    have h49 : r1 5 = 0 := e1.2.2.2 5 0 rfl
    have h50 : r1 6 ≠ 0 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h49
    have h52 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h54 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h55 : r1 9 ≠ 0 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h54
    have h57 : r1 10 = 2 := e1.2.2.2 10 2 rfl
    have h59 : r1 11 = 0 := e1.2.2.2 11 0 rfl
    have h60 : r1 12 ≠ 0 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h59
    have h62 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h64 : r2 13 ≠ 2 := exclude (Ne.symm (e2.1 13)) h62
    have h66 : r2 0 = 0 := e2.2.2.2 0 0 rfl
    have h68 : r2 1 ≠ 0 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h66
    have h70 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h71 : r2 3 ≠ 2 := exclude (Ne.symm (e2.2.1 2 3 rfl)) h70
    have h73 : r2 4 = 0 := e2.2.2.2 4 0 rfl
    have h75 : r2 5 = 2 := e2.2.2.2 5 2 rfl
    have h76 : r2 6 ≠ 2 := exclude (Ne.symm (e2.2.1 5 6 rfl)) h75
    have h78 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h80 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h81 : r2 9 ≠ 2 := exclude (Ne.symm (e2.2.1 8 9 rfl)) h80
    have h83 : r2 10 = 0 := e2.2.2.2 10 0 rfl
    have h85 : r2 11 = 2 := e2.2.2.2 11 2 rfl
    have h86 : r2 12 ≠ 2 := exclude (Ne.symm (e2.2.1 11 12 rfl)) h85
    have h88 : r2 14 = 0 := e2.2.2.2 14 0 rfl
    have h91 : r3 0 = 2 := e3.2.2.2 0 2 rfl
    have h93 : r3 1 ≠ 2 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h91
    have h95 : r3 2 = 0 := e3.2.2.2 2 0 rfl
    have h96 : r3 3 ≠ 0 := exclude (Ne.symm (e3.2.1 2 3 rfl)) h95
    have h98 : r3 4 = 2 := e3.2.2.2 4 2 rfl
    have h100 : r3 5 = 0 := e3.2.2.2 5 0 rfl
    have h101 : r3 6 ≠ 0 := exclude (Ne.symm (e3.2.1 5 6 rfl)) h100
    have h103 : r3 7 = 2 := e3.2.2.2 7 2 rfl
    have h105 : r3 8 = 0 := e3.2.2.2 8 0 rfl
    have h106 : r3 9 ≠ 0 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h105
    have h108 : r3 10 = 2 := e3.2.2.2 10 2 rfl
    have h109 : r4 10 ≠ 2 := exclude (Ne.symm (e4.1 10)) h108
    have h110 : r3 12 = 0 := e3.2.2.2 12 0 rfl
    have h111 : r3 13 ≠ 0 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h110
    have h113 : r3 14 = 2 := e3.2.2.2 14 2 rfl
    have h116 : r4 0 = 0 := e4.2.2.2 0 0 rfl
    have h118 : r4 1 ≠ 0 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h116
    have h120 : r4 2 = 2 := e4.2.2.2 2 2 rfl
    have h121 : r4 3 ≠ 2 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h120
    have h123 : r4 4 = 0 := e4.2.2.2 4 0 rfl
    have h125 : r4 5 = 2 := e4.2.2.2 5 2 rfl
    have h126 : r4 6 ≠ 2 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h125
    have h128 : r4 7 = 0 := e4.2.2.2 7 0 rfl
    have h130 : r4 8 = 2 := e4.2.2.2 8 2 rfl
    have h131 : r4 9 ≠ 2 := exclude (Ne.symm (e4.2.1 8 9 rfl)) h130
    have h133 : r4 11 = 0 := e4.2.2.2 11 0 rfl
    have h135 : r4 12 = 2 := e4.2.2.2 12 2 rfl
    have h136 : r4 13 ≠ 2 := exclude (Ne.symm (e4.2.1 12 13 rfl)) h135
    have h138 : r4 14 = 0 := e4.2.2.2 14 0 rfl
    have h141 : r5 0 = 2 := e5.2.2.2 0 2 rfl
    have h143 : r5 1 ≠ 2 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h141
    have h145 : r5 2 = 0 := e5.2.2.2 2 0 rfl
    have h146 : r5 3 ≠ 0 := exclude (Ne.symm (e5.2.1 2 3 rfl)) h145
    have h148 : r5 4 = 2 := e5.2.2.2 4 2 rfl
    have h150 : r5 5 = 0 := e5.2.2.2 5 0 rfl
    have h151 : r5 6 ≠ 0 := exclude (Ne.symm (e5.2.1 5 6 rfl)) h150
    have h153 : r5 7 = 2 := e5.2.2.2 7 2 rfl
    have h154 : r6 7 ≠ 2 := exclude (Ne.symm (e6.1 7)) h153
    have h155 : r5 9 = 0 := e5.2.2.2 9 0 rfl
    have h156 : r5 10 ≠ 0 := exclude (Ne.symm (e5.2.1 9 10 rfl)) h155
    have h158 : r5 11 = 2 := e5.2.2.2 11 2 rfl
    have h160 : r5 12 = 0 := e5.2.2.2 12 0 rfl
    have h161 : r5 13 ≠ 0 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h160
    have h163 : r5 14 = 2 := e5.2.2.2 14 2 rfl
    have h166 : r6 0 = 0 := e6.2.2.2 0 0 rfl
    have h168 : r6 1 ≠ 0 := exclude (Ne.symm (e6.2.1 0 1 rfl)) h166
    have h170 : r6 2 = 2 := e6.2.2.2 2 2 rfl
    have h171 : r6 3 ≠ 2 := exclude (Ne.symm (e6.2.1 2 3 rfl)) h170
    have h173 : r6 4 = 0 := e6.2.2.2 4 0 rfl
    have h175 : r6 5 = 2 := e6.2.2.2 5 2 rfl
    have h176 : r6 6 ≠ 2 := exclude (Ne.symm (e6.2.1 5 6 rfl)) h175
    have h178 : r6 8 = 0 := e6.2.2.2 8 0 rfl
    have h180 : r6 9 = 2 := e6.2.2.2 9 2 rfl
    have h181 : r6 10 ≠ 2 := exclude (Ne.symm (e6.2.1 9 10 rfl)) h180
    have h183 : r6 11 = 0 := e6.2.2.2 11 0 rfl
    have h185 : r6 12 = 2 := e6.2.2.2 12 2 rfl
    have h186 : r6 13 ≠ 2 := exclude (Ne.symm (e6.2.1 12 13 rfl)) h185
    have h188 : r6 14 = 0 := e6.2.2.2 14 0 rfl
    have h191 : r7 0 = 2 := e7.2.2.2 0 2 rfl
    have h193 : r7 1 ≠ 2 := exclude (Ne.symm (e7.2.1 0 1 rfl)) h191
    have h195 : r7 2 = 0 := e7.2.2.2 2 0 rfl
    have h196 : r7 3 ≠ 0 := exclude (Ne.symm (e7.2.1 2 3 rfl)) h195
    have h197 : r8 2 ≠ 0 := exclude (Ne.symm (e8.1 2)) h195
    have h198 : r7 4 = 2 := e7.2.2.2 4 2 rfl
    have h199 : r8 4 ≠ 2 := exclude (Ne.symm (e8.1 4)) h198
    have h200 : r7 6 = 0 := e7.2.2.2 6 0 rfl
    have h201 : r7 7 ≠ 0 := exclude (Ne.symm (e7.2.1 6 7 rfl)) h200
    have h203 : r7 8 = 2 := e7.2.2.2 8 2 rfl
    have h205 : r7 9 = 0 := e7.2.2.2 9 0 rfl
    have h206 : r7 10 ≠ 0 := exclude (Ne.symm (e7.2.1 9 10 rfl)) h205
    have h208 : r7 11 = 2 := e7.2.2.2 11 2 rfl
    have h210 : r7 12 = 0 := e7.2.2.2 12 0 rfl
    have h211 : r7 13 ≠ 0 := exclude (Ne.symm (e7.2.1 12 13 rfl)) h210
    have h213 : r7 14 = 2 := e7.2.2.2 14 2 rfl
    have h216 : r8 0 = 0 := e8.2.2.2 0 0 rfl
    have h218 : r8 1 ≠ 0 := exclude (Ne.symm (e8.2.1 0 1 rfl)) h216
    have h220 : r8 5 = 0 := e8.2.2.2 5 0 rfl
    have h221 : r9 5 ≠ 0 := exclude (Ne.symm (e9.1 5)) h220
    have h222 : r8 6 = 2 := e8.2.2.2 6 2 rfl
    have h223 : r8 7 ≠ 2 := exclude (Ne.symm (e8.2.1 6 7 rfl)) h222
    have h224 : r9 6 ≠ 2 := exclude (Ne.symm (e9.1 6)) h222
    have h225 : r8 8 = 0 := e8.2.2.2 8 0 rfl
    have h226 : r9 8 ≠ 0 := exclude (Ne.symm (e9.1 8)) h225
    have h227 : r8 9 = 2 := e8.2.2.2 9 2 rfl
    have h228 : r8 10 ≠ 2 := exclude (Ne.symm (e8.2.1 9 10 rfl)) h227
    have h229 : r9 9 ≠ 2 := exclude (Ne.symm (e9.1 9)) h227
    have h230 : r8 11 = 0 := e8.2.2.2 11 0 rfl
    have h231 : r9 11 ≠ 0 := exclude (Ne.symm (e9.1 11)) h230
    have h232 : r8 12 = 2 := e8.2.2.2 12 2 rfl
    have h233 : r8 13 ≠ 2 := exclude (Ne.symm (e8.2.1 12 13 rfl)) h232
    have h234 : r9 12 ≠ 2 := exclude (Ne.symm (e9.1 12)) h232
    have h235 : r8 14 = 0 := e8.2.2.2 14 0 rfl
    have h239 : r9 1 = 2 := e9.2.2.2 1 2 rfl
    have h241 : r9 2 ≠ 2 := exclude (Ne.symm (e9.2.1 1 2 rfl)) h239
    have h242 : r9 2 ≠ 1 := stop 2
    have h243 : r9 3 = 0 := e9.2.2.2 3 0 rfl
    have h245 : r9 4 ≠ 0 := exclude (Ne.symm (e9.2.1 3 4 rfl)) h243
    have h246 : r9 4 ≠ 1 := stop 4
    have h247 : r9 5 ≠ 1 := stop 5
    have h248 : r9 6 ≠ 1 := stop 6
    have h249 : r9 7 ≠ 1 := stop 7
    have h250 : r9 8 ≠ 1 := stop 8
    have h251 : r9 9 ≠ 1 := stop 9
    have h252 : r9 10 ≠ 1 := stop 10
    have h253 : r9 11 ≠ 1 := stop 11
    have h254 : r9 12 ≠ 1 := stop 12
    have h255 : r9 13 ≠ 1 := stop 13
    have h256 : r9 14 = 2 := e9.2.2.2 14 2 rfl
    have h259 : r0 1 ≠ 2 := exclude (e0.2.1 1 2 rfl) h6
    have h262 : r0 3 ≠ 0 := exclude (e0.2.1 3 4 rfl) h11
    have h267 : r0 6 ≠ 0 := exclude (e0.2.1 6 7 rfl) h19
    have h272 : r0 9 ≠ 0 := exclude (e0.2.1 9 10 rfl) h27
    have h277 : r0 12 ≠ 0 := exclude (e0.2.1 12 13 rfl) h35
    have h281 : r1 1 ≠ 0 := exclude (e1.2.1 1 2 rfl) h44
    have h284 : r1 3 ≠ 2 := exclude (e1.2.1 3 4 rfl) h47
    have h289 : r1 6 ≠ 2 := exclude (e1.2.1 6 7 rfl) h52
    have h294 : r1 9 ≠ 2 := exclude (e1.2.1 9 10 rfl) h57
    have h299 : r1 12 ≠ 2 := exclude (e1.2.1 12 13 rfl) h62
    have h304 : r2 1 ≠ 2 := exclude (e2.2.1 1 2 rfl) h70
    have h307 : r2 3 ≠ 0 := exclude (e2.2.1 3 4 rfl) h73
    have h312 : r2 6 ≠ 0 := exclude (e2.2.1 6 7 rfl) h78
    have h317 : r2 9 ≠ 0 := exclude (e2.2.1 9 10 rfl) h83
    have h322 : r2 12 ≠ 0 := exclude (e3.1 12) h110
    have h323 : r2 13 ≠ 0 := exclude (e2.2.1 13 14 rfl) h88
    have h327 : r3 1 ≠ 0 := exclude (e3.2.1 1 2 rfl) h95
    have h330 : r3 3 ≠ 2 := exclude (e3.2.1 3 4 rfl) h98
    have h335 : r3 6 ≠ 2 := exclude (e3.2.1 6 7 rfl) h103
    have h340 : r3 9 ≠ 2 := exclude (e3.2.1 9 10 rfl) h108
    have h347 : r3 13 ≠ 2 := exclude (e3.2.1 13 14 rfl) h113
    have h350 : r4 1 ≠ 2 := exclude (e4.2.1 1 2 rfl) h120
    have h353 : r4 3 ≠ 0 := exclude (e4.2.1 3 4 rfl) h123
    have h358 : r4 6 ≠ 0 := exclude (e4.2.1 6 7 rfl) h128
    have h363 : r4 9 ≠ 0 := exclude (e5.1 9) h155
    have h364 : r4 10 ≠ 0 := exclude (e4.2.1 10 11 rfl) h133
    have h370 : r4 13 ≠ 0 := exclude (e4.2.1 13 14 rfl) h138
    have h373 : r5 1 ≠ 0 := exclude (e5.2.1 1 2 rfl) h145
    have h376 : r5 3 ≠ 2 := exclude (e5.2.1 3 4 rfl) h148
    have h381 : r5 6 ≠ 2 := exclude (e5.2.1 6 7 rfl) h153
    have h388 : r5 10 ≠ 2 := exclude (e5.2.1 10 11 rfl) h158
    have h393 : r5 13 ≠ 2 := exclude (e5.2.1 13 14 rfl) h163
    have h396 : r6 1 ≠ 2 := exclude (e6.2.1 1 2 rfl) h170
    have h399 : r6 3 ≠ 0 := exclude (e6.2.1 3 4 rfl) h173
    have h404 : r6 6 ≠ 0 := exclude (e7.1 6) h200
    have h405 : r6 7 ≠ 0 := exclude (e6.2.1 7 8 rfl) h178
    have h411 : r6 10 ≠ 0 := exclude (e6.2.1 10 11 rfl) h183
    have h416 : r6 13 ≠ 0 := exclude (e6.2.1 13 14 rfl) h188
    have h419 : r7 1 ≠ 0 := exclude (e7.2.1 1 2 rfl) h195
    have h422 : r7 3 ≠ 2 := exclude (e7.2.1 3 4 rfl) h198
    have h429 : r7 7 ≠ 2 := exclude (e7.2.1 7 8 rfl) h203
    have h434 : r7 10 ≠ 2 := exclude (e7.2.1 10 11 rfl) h208
    have h439 : r7 13 ≠ 2 := exclude (e7.2.1 13 14 rfl) h213
    have h442 : r8 1 ≠ 2 := exclude (e9.1 1) h239
    have h443 : r8 3 ≠ 0 := exclude (e9.1 3) h243
    have h444 : r8 4 ≠ 0 := exclude (e8.2.1 4 5 rfl) h220
    have h450 : r8 7 ≠ 0 := exclude (e8.2.1 7 8 rfl) h225
    have h455 : r8 10 ≠ 0 := exclude (e8.2.1 10 11 rfl) h230
    have h460 : r8 13 ≠ 0 := exclude (e8.2.1 13 14 rfl) h235
    have h465 : r9 2 ≠ 0 := exclude (e9.2.1 2 3 rfl) h243
    have h468 : r9 13 ≠ 2 := exclude (e9.2.1 13 14 rfl) h256
    have h470 : r0 1 = 1 := only1 (r0 1) h3 h259 h5
    have h471 : r1 1 ≠ 1 := exclude (Ne.symm (e1.1 1)) h470
    have h472 : r0 3 = 1 := only1 (r0 3) h262 h8 h10
    have h473 : r1 3 ≠ 1 := exclude (Ne.symm (e1.1 3)) h472
    have h474 : r0 6 = 1 := only1 (r0 6) h267 h16 h18
    have h475 : r1 6 ≠ 1 := exclude (Ne.symm (e1.1 6)) h474
    have h476 : r0 9 = 1 := only1 (r0 9) h272 h24 h26
    have h477 : r1 9 ≠ 1 := exclude (Ne.symm (e1.1 9)) h476
    have h478 : r0 12 = 1 := only1 (r0 12) h277 h32 h34
    have h479 : r1 12 ≠ 1 := exclude (Ne.symm (e1.1 12)) h478
    have h480 : r1 1 = 3 := only3 (r1 1) h281 h471 h42
    have h481 : r2 1 ≠ 3 := exclude (Ne.symm (e2.1 1)) h480
    have h482 : r1 3 = 3 := only3 (r1 3) h45 h473 h284
    have h483 : r2 3 ≠ 3 := exclude (Ne.symm (e2.1 3)) h482
    have h484 : r1 6 = 3 := only3 (r1 6) h50 h475 h289
    have h485 : r2 6 ≠ 3 := exclude (Ne.symm (e2.1 6)) h484
    have h486 : r1 9 = 3 := only3 (r1 9) h55 h477 h294
    have h487 : r2 9 ≠ 3 := exclude (Ne.symm (e2.1 9)) h486
    have h488 : r1 12 = 3 := only3 (r1 12) h60 h479 h299
    have h489 : r2 12 ≠ 3 := exclude (Ne.symm (e2.1 12)) h488
    have h491 : r2 1 = 1 := only1 (r2 1) h68 h304 h481
    have h492 : r3 1 ≠ 1 := exclude (Ne.symm (e3.1 1)) h491
    have h493 : r2 3 = 1 := only1 (r2 3) h307 h71 h483
    have h494 : r3 3 ≠ 1 := exclude (Ne.symm (e3.1 3)) h493
    have h495 : r2 6 = 1 := only1 (r2 6) h312 h76 h485
    have h496 : r3 6 ≠ 1 := exclude (Ne.symm (e3.1 6)) h495
    have h497 : r2 9 = 1 := only1 (r2 9) h317 h81 h487
    have h498 : r3 9 ≠ 1 := exclude (Ne.symm (e3.1 9)) h497
    have h499 : r2 12 = 1 := only1 (r2 12) h322 h86 h489
    have h500 : r2 13 ≠ 1 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h499
    have h501 : r2 13 = 3 := only3 (r2 13) h323 h500 h64
    have h502 : r3 13 ≠ 3 := exclude (Ne.symm (e3.1 13)) h501
    have h503 : r3 1 = 3 := only3 (r3 1) h327 h492 h93
    have h504 : r4 1 ≠ 3 := exclude (Ne.symm (e4.1 1)) h503
    have h505 : r3 3 = 3 := only3 (r3 3) h96 h494 h330
    have h506 : r4 3 ≠ 3 := exclude (Ne.symm (e4.1 3)) h505
    have h507 : r3 6 = 3 := only3 (r3 6) h101 h496 h335
    have h508 : r4 6 ≠ 3 := exclude (Ne.symm (e4.1 6)) h507
    have h509 : r3 9 = 3 := only3 (r3 9) h106 h498 h340
    have h510 : r4 9 ≠ 3 := exclude (Ne.symm (e4.1 9)) h509
    have h511 : r3 13 = 1 := only1 (r3 13) h111 h347 h502
    have h512 : r4 13 ≠ 1 := exclude (Ne.symm (e4.1 13)) h511
    have h513 : r4 1 = 1 := only1 (r4 1) h118 h350 h504
    have h514 : r5 1 ≠ 1 := exclude (Ne.symm (e5.1 1)) h513
    have h515 : r4 3 = 1 := only1 (r4 3) h353 h121 h506
    have h516 : r5 3 ≠ 1 := exclude (Ne.symm (e5.1 3)) h515
    have h517 : r4 6 = 1 := only1 (r4 6) h358 h126 h508
    have h518 : r5 6 ≠ 1 := exclude (Ne.symm (e5.1 6)) h517
    have h519 : r4 9 = 1 := only1 (r4 9) h363 h131 h510
    have h520 : r4 10 ≠ 1 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h519
    have h521 : r4 10 = 3 := only3 (r4 10) h364 h520 h109
    have h522 : r5 10 ≠ 3 := exclude (Ne.symm (e5.1 10)) h521
    have h523 : r4 13 = 3 := only3 (r4 13) h370 h512 h136
    have h524 : r5 13 ≠ 3 := exclude (Ne.symm (e5.1 13)) h523
    have h525 : r5 1 = 3 := only3 (r5 1) h373 h514 h143
    have h526 : r6 1 ≠ 3 := exclude (Ne.symm (e6.1 1)) h525
    have h527 : r5 3 = 3 := only3 (r5 3) h146 h516 h376
    have h528 : r6 3 ≠ 3 := exclude (Ne.symm (e6.1 3)) h527
    have h529 : r5 6 = 3 := only3 (r5 6) h151 h518 h381
    have h530 : r6 6 ≠ 3 := exclude (Ne.symm (e6.1 6)) h529
    have h531 : r5 10 = 1 := only1 (r5 10) h156 h388 h522
    have h532 : r6 10 ≠ 1 := exclude (Ne.symm (e6.1 10)) h531
    have h533 : r5 13 = 1 := only1 (r5 13) h161 h393 h524
    have h534 : r6 13 ≠ 1 := exclude (Ne.symm (e6.1 13)) h533
    have h535 : r6 1 = 1 := only1 (r6 1) h168 h396 h526
    have h536 : r7 1 ≠ 1 := exclude (Ne.symm (e7.1 1)) h535
    have h537 : r6 3 = 1 := only1 (r6 3) h399 h171 h528
    have h538 : r7 3 ≠ 1 := exclude (Ne.symm (e7.1 3)) h537
    have h539 : r6 6 = 1 := only1 (r6 6) h404 h176 h530
    have h540 : r6 7 ≠ 1 := exclude (Ne.symm (e6.2.1 6 7 rfl)) h539
    have h541 : r6 7 = 3 := only3 (r6 7) h405 h540 h154
    have h542 : r7 7 ≠ 3 := exclude (Ne.symm (e7.1 7)) h541
    have h543 : r6 10 = 3 := only3 (r6 10) h411 h532 h181
    have h544 : r7 10 ≠ 3 := exclude (Ne.symm (e7.1 10)) h543
    have h545 : r6 13 = 3 := only3 (r6 13) h416 h534 h186
    have h546 : r7 13 ≠ 3 := exclude (Ne.symm (e7.1 13)) h545
    have h547 : r7 1 = 3 := only3 (r7 1) h419 h536 h193
    have h548 : r8 1 ≠ 3 := exclude (Ne.symm (e8.1 1)) h547
    have h549 : r7 3 = 3 := only3 (r7 3) h196 h538 h422
    have h550 : r8 3 ≠ 3 := exclude (Ne.symm (e8.1 3)) h549
    have h551 : r7 7 = 1 := only1 (r7 7) h201 h429 h542
    have h552 : r8 7 ≠ 1 := exclude (Ne.symm (e8.1 7)) h551
    have h553 : r7 10 = 1 := only1 (r7 10) h206 h434 h544
    have h554 : r8 10 ≠ 1 := exclude (Ne.symm (e8.1 10)) h553
    have h555 : r7 13 = 1 := only1 (r7 13) h211 h439 h546
    have h556 : r8 13 ≠ 1 := exclude (Ne.symm (e8.1 13)) h555
    have h557 : r8 1 = 1 := only1 (r8 1) h218 h442 h548
    have h558 : r8 2 ≠ 1 := exclude (Ne.symm (e8.2.1 1 2 rfl)) h557
    have h559 : r8 7 = 3 := only3 (r8 7) h450 h552 h223
    have h560 : r9 7 ≠ 3 := exclude (Ne.symm (e9.1 7)) h559
    have h561 : r8 10 = 3 := only3 (r8 10) h455 h554 h228
    have h562 : r9 10 ≠ 3 := exclude (Ne.symm (e9.1 10)) h561
    have h563 : r8 13 = 3 := only3 (r8 13) h460 h556 h233
    have h564 : r9 13 ≠ 3 := exclude (Ne.symm (e9.1 13)) h563
    have h566 : r9 2 = 3 := only3 (r9 2) h465 h242 h241
    have h567 : r9 13 = 0 := only0 (r9 13) h255 h468 h564
    have h569 : r8 2 ≠ 3 := exclude (e9.1 2) h566
    have h570 : r9 12 ≠ 0 := exclude (e9.2.1 12 13 rfl) h567
    have h572 : r8 2 = 2 := only2 (r8 2) h197 h558 h569
    have h573 : r8 3 ≠ 2 := exclude (Ne.symm (e8.2.1 2 3 rfl)) h572
    have h574 : r8 3 = 1 := only1 (r8 3) h443 h573 h550
    have h575 : r8 4 ≠ 1 := exclude (Ne.symm (e8.2.1 3 4 rfl)) h574
    have h576 : r8 4 = 3 := only3 (r8 4) h444 h575 h199
    have h577 : r9 4 ≠ 3 := exclude (Ne.symm (e9.1 4)) h576
    have h578 : r9 4 = 2 := only2 (r9 4) h245 h246 h577
    have h579 : r9 5 ≠ 2 := exclude (Ne.symm (e9.2.1 4 5 rfl)) h578
    have h580 : r9 5 = 3 := only3 (r9 5) h221 h247 h579
    have h581 : r9 6 ≠ 3 := exclude (Ne.symm (e9.2.1 5 6 rfl)) h580
    have h582 : r9 6 = 0 := only0 (r9 6) h248 h224 h581
    have h583 : r9 7 ≠ 0 := exclude (Ne.symm (e9.2.1 6 7 rfl)) h582
    have h584 : r9 7 = 2 := only2 (r9 7) h583 h249 h560
    have h585 : r9 8 ≠ 2 := exclude (Ne.symm (e9.2.1 7 8 rfl)) h584
    have h586 : r9 8 = 3 := only3 (r9 8) h226 h250 h585
    have h587 : r9 9 ≠ 3 := exclude (Ne.symm (e9.2.1 8 9 rfl)) h586
    have h588 : r9 9 = 0 := only0 (r9 9) h251 h229 h587
    have h589 : r9 10 ≠ 0 := exclude (Ne.symm (e9.2.1 9 10 rfl)) h588
    have h590 : r9 10 = 2 := only2 (r9 10) h589 h252 h562
    have h591 : r9 11 ≠ 2 := exclude (Ne.symm (e9.2.1 10 11 rfl)) h590
    have h592 : r9 11 = 3 := only3 (r9 11) h231 h253 h591
    have h593 : r9 12 ≠ 3 := exclude (Ne.symm (e9.2.1 11 12 rfl)) h592
    exact empty (r9 12) h570 h254 h234 h593

end stairs15

namespace three15

def mask (w : Full 15) : Prop :=
  w 0 ≠ 0 ∧
  w 1 ≠ 3 ∧
  w 2 ≠ 2 ∧
  w 3 ≠ 0 ∧
  w 4 ≠ 3 ∧
  w 5 ≠ 2 ∧
  w 6 ≠ 0 ∧
  w 7 ≠ 3 ∧
  w 8 ≠ 2 ∧
  w 10 ≠ 3 ∧
  w 11 ≠ 2 ∧
  w 12 ≠ 0 ∧
  w 13 ≠ 3 ∧
  w 14 ≠ 2

theorem cut : Strip.Return.Cut (Grid.rect 15 3)
    Blocks.three15.a Blocks.three15.d Blocks.three15.z := by
  refine Strip.Return.Cut.backward mask ?_ ?_ ?_
  -- three15/A
  · rintro src dst ⟨r0, e0, last⟩ stop
    change r0 = dst at last
    subst dst
    have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h3 : r0 1 ≠ 1 := stop 1
    have h4 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h7 : r0 3 = 0 := e0.2.2.2 3 0 rfl
    have h9 : r0 4 ≠ 0 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h7
    have h10 : r0 4 ≠ 1 := stop 4
    have h11 : r0 5 = 2 := e0.2.2.2 5 2 rfl
    have h14 : r0 6 = 0 := e0.2.2.2 6 0 rfl
    have h16 : r0 7 ≠ 0 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h14
    have h17 : r0 7 ≠ 1 := stop 7
    have h18 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h21 : r0 9 = 0 := e0.2.2.2 9 0 rfl
    have h23 : r0 10 ≠ 0 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h21
    have h24 : r0 10 ≠ 1 := stop 10
    have h25 : r0 11 = 2 := e0.2.2.2 11 2 rfl
    have h28 : r0 12 = 0 := e0.2.2.2 12 0 rfl
    have h30 : r0 13 ≠ 0 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h28
    have h31 : r0 13 ≠ 1 := stop 13
    have h32 : r0 14 = 2 := e0.2.2.2 14 2 rfl
    have h36 : r0 1 ≠ 2 := exclude (e0.2.1 1 2 rfl) h4
    have h40 : r0 4 ≠ 2 := exclude (e0.2.1 4 5 rfl) h11
    have h44 : r0 7 ≠ 2 := exclude (e0.2.1 7 8 rfl) h18
    have h48 : r0 10 ≠ 2 := exclude (e0.2.1 10 11 rfl) h25
    have h52 : r0 13 ≠ 2 := exclude (e0.2.1 13 14 rfl) h32
    have h55 : r0 1 = 3 := only3 (r0 1) h2 h3 h36
    have h56 : r0 4 = 3 := only3 (r0 4) h9 h10 h40
    have h57 : r0 7 = 3 := only3 (r0 7) h16 h17 h44
    have h58 : r0 10 = 3 := only3 (r0 10) h23 h24 h48
    have h59 : r0 13 = 3 := only3 (r0 13) h30 h31 h52
    exact ⟨exclude (e0.1 0) h0,
      exclude (e0.1 1) h55,
      exclude (e0.1 2) h4,
      exclude (e0.1 3) h7,
      exclude (e0.1 4) h56,
      exclude (e0.1 5) h11,
      exclude (e0.1 6) h14,
      exclude (e0.1 7) h57,
      exclude (e0.1 8) h18,
      exclude (e0.1 10) h58,
      exclude (e0.1 11) h25,
      exclude (e0.1 12) h28,
      exclude (e0.1 13) h59,
      exclude (e0.1 14) h32⟩
  -- three15/D
  · rintro src dst ⟨r0, e0, r1, e1, last⟩ far
    change r1 = dst at last
    subst dst
    have h0 : r1 0 = 2 := e1.2.2.2 0 2 rfl
    have h3 : r1 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h0
    have h5 : r1 1 ≠ 3 := far.2.1
    have h6 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h10 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h11 : r1 4 ≠ 2 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h10
    have h13 : r1 4 ≠ 3 := far.2.2.2.2.1
    have h14 : r1 5 = 0 := e1.2.2.2 5 0 rfl
    have h18 : r1 6 = 2 := e1.2.2.2 6 2 rfl
    have h19 : r1 7 ≠ 2 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h18
    have h21 : r1 7 ≠ 3 := far.2.2.2.2.2.2.2.1
    have h22 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h26 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h27 : r1 10 ≠ 2 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h26
    have h29 : r1 10 ≠ 3 := far.2.2.2.2.2.2.2.2.2.1
    have h30 : r1 11 = 1 := e1.2.2.2 11 1 rfl
    have h34 : r1 12 = 2 := e1.2.2.2 12 2 rfl
    have h36 : r1 13 ≠ 2 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h34
    have h38 : r1 13 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h39 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h43 : r0 0 = 0 := e0.2.2.2 0 0 rfl
    have h45 : r0 1 ≠ 0 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h43
    have h46 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h47 : r0 3 = 0 := e0.2.2.2 3 0 rfl
    have h48 : r0 4 ≠ 0 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h47
    have h49 : r0 5 = 2 := e0.2.2.2 5 2 rfl
    have h50 : r0 6 = 0 := e0.2.2.2 6 0 rfl
    have h51 : r0 7 ≠ 0 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h50
    have h52 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h53 : r0 9 = 1 := e0.2.2.2 9 1 rfl
    have h54 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h53
    have h55 : r0 11 = 2 := e0.2.2.2 11 2 rfl
    have h56 : r0 12 = 0 := e0.2.2.2 12 0 rfl
    have h57 : r0 13 ≠ 0 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h56
    have h58 : r0 14 = 2 := e0.2.2.2 14 2 rfl
    have h61 : r1 1 ≠ 0 := exclude (e1.2.1 1 2 rfl) h6
    have h66 : r1 4 ≠ 0 := exclude (e1.2.1 4 5 rfl) h14
    have h71 : r1 7 ≠ 0 := exclude (e1.2.1 7 8 rfl) h22
    have h76 : r1 10 ≠ 1 := exclude (e1.2.1 10 11 rfl) h30
    have h80 : r1 13 ≠ 0 := exclude (e1.2.1 13 14 rfl) h39
    have h83 : r0 1 ≠ 2 := exclude (e0.2.1 1 2 rfl) h46
    have h88 : r0 4 ≠ 2 := exclude (e0.2.1 4 5 rfl) h49
    have h93 : r0 7 ≠ 2 := exclude (e0.2.1 7 8 rfl) h52
    have h98 : r0 10 ≠ 2 := exclude (e0.2.1 10 11 rfl) h55
    have h103 : r0 13 ≠ 2 := exclude (e0.2.1 13 14 rfl) h58
    have h105 : r1 1 = 1 := only1 (r1 1) h61 h3 h5
    have h106 : r0 1 ≠ 1 := exclude (e1.1 1) h105
    have h107 : r1 4 = 1 := only1 (r1 4) h66 h11 h13
    have h108 : r0 4 ≠ 1 := exclude (e1.1 4) h107
    have h109 : r1 7 = 1 := only1 (r1 7) h71 h19 h21
    have h110 : r0 7 ≠ 1 := exclude (e1.1 7) h109
    have h111 : r1 10 = 0 := only0 (r1 10) h76 h27 h29
    have h112 : r0 10 ≠ 0 := exclude (e1.1 10) h111
    have h113 : r1 13 = 1 := only1 (r1 13) h80 h36 h38
    have h114 : r0 13 ≠ 1 := exclude (e1.1 13) h113
    have h115 : r0 1 = 3 := only3 (r0 1) h45 h106 h83
    have h116 : r0 4 = 3 := only3 (r0 4) h48 h108 h88
    have h117 : r0 7 = 3 := only3 (r0 7) h51 h110 h93
    have h118 : r0 10 = 3 := only3 (r0 10) h112 h54 h98
    have h119 : r0 13 = 3 := only3 (r0 13) h57 h114 h103
    exact ⟨exclude (e0.1 0) h43,
      exclude (e0.1 1) h115,
      exclude (e0.1 2) h46,
      exclude (e0.1 3) h47,
      exclude (e0.1 4) h116,
      exclude (e0.1 5) h49,
      exclude (e0.1 6) h50,
      exclude (e0.1 7) h117,
      exclude (e0.1 8) h52,
      exclude (e0.1 10) h118,
      exclude (e0.1 11) h55,
      exclude (e0.1 12) h56,
      exclude (e0.1 13) h119,
      exclude (e0.1 14) h58⟩
  -- three15/DZ
  · rintro middle dst ⟨src, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, splitEq⟩ ⟨r8, e8, r9, e9, last⟩ far
    change r7 = middle at splitEq
    subst middle
    change r9 = dst at last
    subst dst
    have h0 : r9 0 = 2 := e9.2.2.2 0 2 rfl
    have h3 : r9 1 ≠ 2 := exclude (Ne.symm (e9.2.1 0 1 rfl)) h0
    have h5 : r9 1 ≠ 3 := far.2.1
    have h6 : r9 2 = 0 := e9.2.2.2 2 0 rfl
    have h10 : r9 3 = 2 := e9.2.2.2 3 2 rfl
    have h11 : r9 4 ≠ 2 := exclude (Ne.symm (e9.2.1 3 4 rfl)) h10
    have h13 : r9 4 ≠ 3 := far.2.2.2.2.1
    have h14 : r9 5 = 0 := e9.2.2.2 5 0 rfl
    have h18 : r9 6 = 2 := e9.2.2.2 6 2 rfl
    have h19 : r9 7 ≠ 2 := exclude (Ne.symm (e9.2.1 6 7 rfl)) h18
    have h21 : r9 7 ≠ 3 := far.2.2.2.2.2.2.2.1
    have h22 : r9 8 = 0 := e9.2.2.2 8 0 rfl
    have h26 : r9 9 = 2 := e9.2.2.2 9 2 rfl
    have h27 : r9 10 ≠ 2 := exclude (Ne.symm (e9.2.1 9 10 rfl)) h26
    have h29 : r9 10 ≠ 3 := far.2.2.2.2.2.2.2.2.2.1
    have h30 : r9 11 = 1 := e9.2.2.2 11 1 rfl
    have h34 : r9 12 = 2 := e9.2.2.2 12 2 rfl
    have h36 : r9 13 ≠ 2 := exclude (Ne.symm (e9.2.1 12 13 rfl)) h34
    have h38 : r9 13 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h39 : r9 14 = 0 := e9.2.2.2 14 0 rfl
    have h43 : r8 0 = 0 := e8.2.2.2 0 0 rfl
    have h45 : r8 1 ≠ 0 := exclude (Ne.symm (e8.2.1 0 1 rfl)) h43
    have h47 : r8 2 = 2 := e8.2.2.2 2 2 rfl
    have h49 : r8 3 = 0 := e8.2.2.2 3 0 rfl
    have h50 : r8 4 ≠ 0 := exclude (Ne.symm (e8.2.1 3 4 rfl)) h49
    have h52 : r8 5 = 2 := e8.2.2.2 5 2 rfl
    have h54 : r8 6 = 0 := e8.2.2.2 6 0 rfl
    have h55 : r8 7 ≠ 0 := exclude (Ne.symm (e8.2.1 6 7 rfl)) h54
    have h57 : r8 8 = 2 := e8.2.2.2 8 2 rfl
    have h59 : r8 9 = 1 := e8.2.2.2 9 1 rfl
    have h60 : r8 10 ≠ 1 := exclude (Ne.symm (e8.2.1 9 10 rfl)) h59
    have h62 : r8 11 = 2 := e8.2.2.2 11 2 rfl
    have h64 : r8 12 = 0 := e8.2.2.2 12 0 rfl
    have h65 : r8 13 ≠ 0 := exclude (Ne.symm (e8.2.1 12 13 rfl)) h64
    have h67 : r8 14 = 2 := e8.2.2.2 14 2 rfl
    have h70 : r7 0 = 2 := e7.2.2.2 0 2 rfl
    have h72 : r7 1 ≠ 2 := exclude (Ne.symm (e7.2.1 0 1 rfl)) h70
    have h74 : r7 2 = 0 := e7.2.2.2 2 0 rfl
    have h76 : r7 3 = 1 := e7.2.2.2 3 1 rfl
    have h77 : r7 4 ≠ 1 := exclude (Ne.symm (e7.2.1 3 4 rfl)) h76
    have h79 : r7 5 = 0 := e7.2.2.2 5 0 rfl
    have h81 : r7 6 = 2 := e7.2.2.2 6 2 rfl
    have h82 : r7 7 ≠ 2 := exclude (Ne.symm (e7.2.1 6 7 rfl)) h81
    have h84 : r7 8 = 0 := e7.2.2.2 8 0 rfl
    have h87 : r7 9 = 2 := e7.2.2.2 9 2 rfl
    have h88 : r7 10 ≠ 2 := exclude (Ne.symm (e7.2.1 9 10 rfl)) h87
    have h90 : r7 11 = 1 := e7.2.2.2 11 1 rfl
    have h93 : r7 12 = 2 := e7.2.2.2 12 2 rfl
    have h94 : r7 13 ≠ 2 := exclude (Ne.symm (e7.2.1 12 13 rfl)) h93
    have h96 : r7 14 = 0 := e7.2.2.2 14 0 rfl
    have h99 : r6 0 = 0 := e6.2.2.2 0 0 rfl
    have h101 : r6 1 ≠ 0 := exclude (Ne.symm (e6.2.1 0 1 rfl)) h99
    have h103 : r6 2 = 2 := e6.2.2.2 2 2 rfl
    have h106 : r6 3 = 0 := e6.2.2.2 3 0 rfl
    have h107 : r6 4 ≠ 0 := exclude (Ne.symm (e6.2.1 3 4 rfl)) h106
    have h109 : r6 5 = 1 := e6.2.2.2 5 1 rfl
    have h112 : r6 6 = 0 := e6.2.2.2 6 0 rfl
    have h113 : r6 7 ≠ 0 := exclude (Ne.symm (e6.2.1 6 7 rfl)) h112
    have h115 : r6 8 = 2 := e6.2.2.2 8 2 rfl
    have h117 : r6 9 = 1 := e6.2.2.2 9 1 rfl
    have h118 : r6 10 ≠ 1 := exclude (Ne.symm (e6.2.1 9 10 rfl)) h117
    have h120 : r6 11 = 2 := e6.2.2.2 11 2 rfl
    have h122 : r6 12 = 0 := e6.2.2.2 12 0 rfl
    have h123 : r6 13 ≠ 0 := exclude (Ne.symm (e6.2.1 12 13 rfl)) h122
    have h125 : r6 14 = 2 := e6.2.2.2 14 2 rfl
    have h128 : r5 0 = 2 := e5.2.2.2 0 2 rfl
    have h130 : r5 1 ≠ 2 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h128
    have h132 : r5 2 = 0 := e5.2.2.2 2 0 rfl
    have h133 : r4 2 ≠ 0 := exclude (e5.1 2) h132
    have h134 : r5 3 = 1 := e5.2.2.2 3 1 rfl
    have h135 : r5 4 ≠ 1 := exclude (Ne.symm (e5.2.1 3 4 rfl)) h134
    have h136 : r4 3 ≠ 1 := exclude (e5.1 3) h134
    have h137 : r5 5 = 2 := e5.2.2.2 5 2 rfl
    have h139 : r4 5 ≠ 2 := exclude (e5.1 5) h137
    have h140 : r5 6 = 1 := e5.2.2.2 6 1 rfl
    have h141 : r5 7 ≠ 1 := exclude (Ne.symm (e5.2.1 6 7 rfl)) h140
    have h142 : r4 6 ≠ 1 := exclude (e5.1 6) h140
    have h143 : r5 8 = 0 := e5.2.2.2 8 0 rfl
    have h145 : r4 8 ≠ 0 := exclude (e5.1 8) h143
    have h146 : r5 9 = 2 := e5.2.2.2 9 2 rfl
    have h147 : r5 10 ≠ 2 := exclude (Ne.symm (e5.2.1 9 10 rfl)) h146
    have h148 : r4 9 ≠ 2 := exclude (e5.1 9) h146
    have h149 : r5 11 = 1 := e5.2.2.2 11 1 rfl
    have h151 : r4 11 ≠ 1 := exclude (e5.1 11) h149
    have h152 : r5 12 = 2 := e5.2.2.2 12 2 rfl
    have h153 : r5 13 ≠ 2 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h152
    have h154 : r4 12 ≠ 2 := exclude (e5.1 12) h152
    have h155 : r5 14 = 0 := e5.2.2.2 14 0 rfl
    have h158 : r4 0 = 0 := e4.2.2.2 0 0 rfl
    have h160 : r4 1 ≠ 0 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h158
    have h162 : r4 14 = 2 := e4.2.2.2 14 2 rfl
    have h164 : r3 14 ≠ 2 := exclude (e4.1 14) h162
    have h166 : r3 1 = 2 := e3.2.2.2 1 2 rfl
    have h169 : r3 2 = 1 := e3.2.2.2 2 1 rfl
    have h172 : r3 3 = 0 := e3.2.2.2 3 0 rfl
    have h175 : r3 4 = 2 := e3.2.2.2 4 2 rfl
    have h178 : r3 5 = 0 := e3.2.2.2 5 0 rfl
    have h181 : r3 6 = 2 := e3.2.2.2 6 2 rfl
    have h184 : r3 7 = 1 := e3.2.2.2 7 1 rfl
    have h187 : r3 8 = 2 := e3.2.2.2 8 2 rfl
    have h190 : r3 9 = 0 := e3.2.2.2 9 0 rfl
    have h193 : r3 10 = 1 := e3.2.2.2 10 1 rfl
    have h196 : r3 11 = 0 := e3.2.2.2 11 0 rfl
    have h199 : r3 12 = 1 := e3.2.2.2 12 1 rfl
    have h200 : r3 13 ≠ 1 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h199
    have h202 : r3 14 ≠ 1 := e3.2.2.1 14 (by decide)
    have h204 : r2 1 = 1 := e2.2.2.2 1 1 rfl
    have h205 : r1 1 ≠ 1 := exclude (e2.1 1) h204
    have h206 : r2 2 = 0 := e2.2.2.2 2 0 rfl
    have h207 : r1 2 ≠ 0 := exclude (e2.1 2) h206
    have h208 : r2 3 = 2 := e2.2.2.2 3 2 rfl
    have h209 : r1 3 ≠ 2 := exclude (e2.1 3) h208
    have h210 : r2 4 = 0 := e2.2.2.2 4 0 rfl
    have h211 : r1 4 ≠ 0 := exclude (e2.1 4) h210
    have h212 : r2 5 = 2 := e2.2.2.2 5 2 rfl
    have h213 : r1 5 ≠ 2 := exclude (e2.1 5) h212
    have h214 : r2 6 = 0 := e2.2.2.2 6 0 rfl
    have h216 : r1 6 ≠ 0 := exclude (e2.1 6) h214
    have h217 : r2 7 = 2 := e2.2.2.2 7 2 rfl
    have h218 : r1 7 ≠ 2 := exclude (e2.1 7) h217
    have h219 : r2 8 = 0 := e2.2.2.2 8 0 rfl
    have h220 : r1 8 ≠ 0 := exclude (e2.1 8) h219
    have h221 : r2 9 = 2 := e2.2.2.2 9 2 rfl
    have h223 : r1 9 ≠ 2 := exclude (e2.1 9) h221
    have h224 : r2 10 = 0 := e2.2.2.2 10 0 rfl
    have h225 : r1 10 ≠ 0 := exclude (e2.1 10) h224
    have h226 : r2 11 = 2 := e2.2.2.2 11 2 rfl
    have h228 : r1 11 ≠ 2 := exclude (e2.1 11) h226
    have h229 : r2 12 = 0 := e2.2.2.2 12 0 rfl
    have h231 : r1 12 ≠ 0 := exclude (e2.1 12) h229
    have h232 : r2 13 = 2 := e2.2.2.2 13 2 rfl
    have h233 : r2 14 ≠ 2 := exclude (Ne.symm (e2.2.1 13 14 rfl)) h232
    have h234 : r1 13 ≠ 2 := exclude (e2.1 13) h232
    have h235 : r2 14 ≠ 1 := e2.2.2.1 14 (by decide)
    have h236 : r1 0 = 2 := e1.2.2.2 0 2 rfl
    have h238 : r1 1 ≠ 2 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h236
    have h240 : r1 14 ≠ 1 := e1.2.2.1 14 (by decide)
    have h242 : r0 1 = 0 := e0.2.2.2 1 0 rfl
    have h245 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h248 : r0 3 = 0 := e0.2.2.2 3 0 rfl
    have h251 : r0 4 = 2 := e0.2.2.2 4 2 rfl
    have h254 : r0 5 = 0 := e0.2.2.2 5 0 rfl
    have h257 : r0 6 = 2 := e0.2.2.2 6 2 rfl
    have h260 : r0 7 = 0 := e0.2.2.2 7 0 rfl
    have h263 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h266 : r0 9 = 0 := e0.2.2.2 9 0 rfl
    have h269 : r0 10 = 2 := e0.2.2.2 10 2 rfl
    have h272 : r0 11 = 0 := e0.2.2.2 11 0 rfl
    have h275 : r0 12 = 2 := e0.2.2.2 12 2 rfl
    have h278 : r0 13 = 0 := e0.2.2.2 13 0 rfl
    have h281 : r0 14 = 2 := e0.2.2.2 14 2 rfl
    have h284 : r9 1 ≠ 0 := exclude (e9.2.1 1 2 rfl) h6
    have h289 : r9 4 ≠ 0 := exclude (e9.2.1 4 5 rfl) h14
    have h294 : r9 7 ≠ 0 := exclude (e9.2.1 7 8 rfl) h22
    have h299 : r9 10 ≠ 1 := exclude (e9.2.1 10 11 rfl) h30
    have h303 : r9 13 ≠ 0 := exclude (e9.2.1 13 14 rfl) h39
    have h306 : r8 1 ≠ 2 := exclude (e8.2.1 1 2 rfl) h47
    have h311 : r8 4 ≠ 2 := exclude (e8.2.1 4 5 rfl) h52
    have h316 : r8 7 ≠ 2 := exclude (e8.2.1 7 8 rfl) h57
    have h321 : r8 10 ≠ 2 := exclude (e8.2.1 10 11 rfl) h62
    have h326 : r8 13 ≠ 2 := exclude (e8.2.1 13 14 rfl) h67
    have h329 : r7 1 ≠ 0 := exclude (e7.2.1 1 2 rfl) h74
    have h334 : r7 4 ≠ 0 := exclude (e7.2.1 4 5 rfl) h79
    have h339 : r7 7 ≠ 0 := exclude (e7.2.1 7 8 rfl) h84
    have h343 : r7 10 ≠ 1 := exclude (e7.2.1 10 11 rfl) h90
    have h347 : r7 13 ≠ 0 := exclude (e7.2.1 13 14 rfl) h96
    have h350 : r6 1 ≠ 2 := exclude (e6.2.1 1 2 rfl) h103
    have h354 : r6 4 ≠ 1 := exclude (e6.2.1 4 5 rfl) h109
    have h358 : r6 7 ≠ 2 := exclude (e6.2.1 7 8 rfl) h115
    have h363 : r6 10 ≠ 2 := exclude (e6.2.1 10 11 rfl) h120
    have h368 : r6 13 ≠ 2 := exclude (e6.2.1 13 14 rfl) h125
    have h371 : r5 1 ≠ 0 := exclude (e5.2.1 1 2 rfl) h132
    have h376 : r5 4 ≠ 2 := exclude (e5.2.1 4 5 rfl) h137
    have h380 : r5 7 ≠ 0 := exclude (e5.2.1 7 8 rfl) h143
    have h384 : r5 10 ≠ 1 := exclude (e5.2.1 10 11 rfl) h149
    have h388 : r5 13 ≠ 0 := exclude (e5.2.1 13 14 rfl) h155
    have h391 : r4 1 ≠ 2 := exclude (Ne.symm (e4.1 1)) h166
    have h392 : r4 2 ≠ 1 := exclude (Ne.symm (e4.1 2)) h169
    have h393 : r4 3 ≠ 0 := exclude (Ne.symm (e4.1 3)) h172
    have h394 : r4 4 ≠ 2 := exclude (Ne.symm (e4.1 4)) h175
    have h395 : r4 5 ≠ 0 := exclude (Ne.symm (e4.1 5)) h178
    have h396 : r4 6 ≠ 2 := exclude (Ne.symm (e4.1 6)) h181
    have h397 : r4 7 ≠ 1 := exclude (Ne.symm (e4.1 7)) h184
    have h398 : r4 8 ≠ 2 := exclude (Ne.symm (e4.1 8)) h187
    have h399 : r4 9 ≠ 0 := exclude (Ne.symm (e4.1 9)) h190
    have h400 : r4 10 ≠ 1 := exclude (Ne.symm (e4.1 10)) h193
    have h401 : r4 11 ≠ 0 := exclude (Ne.symm (e4.1 11)) h196
    have h402 : r4 12 ≠ 1 := exclude (Ne.symm (e4.1 12)) h199
    have h403 : r4 13 ≠ 2 := exclude (e4.2.1 13 14 rfl) h162
    have h431 : r3 13 ≠ 2 := exclude (Ne.symm (e3.1 13)) h232
    have h458 : r1 1 ≠ 0 := exclude (Ne.symm (e1.1 1)) h242
    have h459 : r1 2 ≠ 2 := exclude (Ne.symm (e1.1 2)) h245
    have h460 : r1 3 ≠ 0 := exclude (Ne.symm (e1.1 3)) h248
    have h461 : r1 4 ≠ 2 := exclude (Ne.symm (e1.1 4)) h251
    have h462 : r1 5 ≠ 0 := exclude (Ne.symm (e1.1 5)) h254
    have h463 : r1 6 ≠ 2 := exclude (Ne.symm (e1.1 6)) h257
    have h464 : r1 7 ≠ 0 := exclude (Ne.symm (e1.1 7)) h260
    have h465 : r1 8 ≠ 2 := exclude (Ne.symm (e1.1 8)) h263
    have h466 : r1 9 ≠ 0 := exclude (Ne.symm (e1.1 9)) h266
    have h467 : r1 10 ≠ 2 := exclude (Ne.symm (e1.1 10)) h269
    have h468 : r1 11 ≠ 0 := exclude (Ne.symm (e1.1 11)) h272
    have h469 : r1 12 ≠ 2 := exclude (Ne.symm (e1.1 12)) h275
    have h470 : r1 13 ≠ 0 := exclude (Ne.symm (e1.1 13)) h278
    have h471 : r1 14 ≠ 2 := exclude (Ne.symm (e1.1 14)) h281
    have h488 : r9 1 = 1 := only1 (r9 1) h284 h3 h5
    have h489 : r8 1 ≠ 1 := exclude (e9.1 1) h488
    have h490 : r9 4 = 1 := only1 (r9 4) h289 h11 h13
    have h491 : r8 4 ≠ 1 := exclude (e9.1 4) h490
    have h492 : r9 7 = 1 := only1 (r9 7) h294 h19 h21
    have h493 : r8 7 ≠ 1 := exclude (e9.1 7) h492
    have h494 : r9 10 = 0 := only0 (r9 10) h299 h27 h29
    have h495 : r8 10 ≠ 0 := exclude (e9.1 10) h494
    have h496 : r9 13 = 1 := only1 (r9 13) h303 h36 h38
    have h497 : r8 13 ≠ 1 := exclude (e9.1 13) h496
    have h498 : r8 1 = 3 := only3 (r8 1) h45 h489 h306
    have h499 : r7 1 ≠ 3 := exclude (e8.1 1) h498
    have h500 : r8 4 = 3 := only3 (r8 4) h50 h491 h311
    have h501 : r7 4 ≠ 3 := exclude (e8.1 4) h500
    have h502 : r8 7 = 3 := only3 (r8 7) h55 h493 h316
    have h503 : r7 7 ≠ 3 := exclude (e8.1 7) h502
    have h504 : r8 10 = 3 := only3 (r8 10) h495 h60 h321
    have h505 : r7 10 ≠ 3 := exclude (e8.1 10) h504
    have h506 : r8 13 = 3 := only3 (r8 13) h65 h497 h326
    have h507 : r7 13 ≠ 3 := exclude (e8.1 13) h506
    have h508 : r7 1 = 1 := only1 (r7 1) h329 h72 h499
    have h509 : r6 1 ≠ 1 := exclude (e7.1 1) h508
    have h510 : r7 4 = 2 := only2 (r7 4) h334 h77 h501
    have h511 : r6 4 ≠ 2 := exclude (e7.1 4) h510
    have h512 : r7 7 = 1 := only1 (r7 7) h339 h82 h503
    have h513 : r6 7 ≠ 1 := exclude (e7.1 7) h512
    have h514 : r7 10 = 0 := only0 (r7 10) h343 h88 h505
    have h515 : r6 10 ≠ 0 := exclude (e7.1 10) h514
    have h516 : r7 13 = 1 := only1 (r7 13) h347 h94 h507
    have h517 : r6 13 ≠ 1 := exclude (e7.1 13) h516
    have h518 : r6 1 = 3 := only3 (r6 1) h101 h509 h350
    have h519 : r5 1 ≠ 3 := exclude (e6.1 1) h518
    have h520 : r6 4 = 3 := only3 (r6 4) h107 h354 h511
    have h521 : r5 4 ≠ 3 := exclude (e6.1 4) h520
    have h522 : r6 7 = 3 := only3 (r6 7) h113 h513 h358
    have h523 : r5 7 ≠ 3 := exclude (e6.1 7) h522
    have h524 : r6 10 = 3 := only3 (r6 10) h515 h118 h363
    have h525 : r5 10 ≠ 3 := exclude (e6.1 10) h524
    have h526 : r6 13 = 3 := only3 (r6 13) h123 h517 h368
    have h527 : r5 13 ≠ 3 := exclude (e6.1 13) h526
    have h528 : r5 1 = 1 := only1 (r5 1) h371 h130 h519
    have h529 : r4 1 ≠ 1 := exclude (e5.1 1) h528
    have h530 : r5 4 = 0 := only0 (r5 4) h135 h376 h521
    have h531 : r4 4 ≠ 0 := exclude (e5.1 4) h530
    have h532 : r5 7 = 2 := only2 (r5 7) h380 h141 h523
    have h533 : r4 7 ≠ 2 := exclude (e5.1 7) h532
    have h534 : r5 10 = 0 := only0 (r5 10) h384 h147 h525
    have h535 : r4 10 ≠ 0 := exclude (e5.1 10) h534
    have h536 : r5 13 = 1 := only1 (r5 13) h388 h153 h527
    have h537 : r4 13 ≠ 1 := exclude (e5.1 13) h536
    have h538 : r4 1 = 3 := only3 (r4 1) h160 h529 h391
    have h539 : r4 2 ≠ 3 := exclude (Ne.symm (e4.2.1 1 2 rfl)) h538
    have h540 : r4 2 = 2 := only2 (r4 2) h133 h392 h539
    have h541 : r4 3 ≠ 2 := exclude (Ne.symm (e4.2.1 2 3 rfl)) h540
    have h542 : r4 3 = 3 := only3 (r4 3) h393 h136 h541
    have h543 : r4 4 ≠ 3 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h542
    have h544 : r4 4 = 1 := only1 (r4 4) h531 h394 h543
    have h545 : r4 5 ≠ 1 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h544
    have h546 : r4 5 = 3 := only3 (r4 5) h395 h545 h139
    have h547 : r4 6 ≠ 3 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h546
    have h548 : r4 6 = 0 := only0 (r4 6) h142 h396 h547
    have h549 : r4 7 ≠ 0 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h548
    have h550 : r4 7 = 3 := only3 (r4 7) h549 h397 h533
    have h551 : r4 8 ≠ 3 := exclude (Ne.symm (e4.2.1 7 8 rfl)) h550
    have h552 : r4 8 = 1 := only1 (r4 8) h145 h398 h551
    have h553 : r4 9 ≠ 1 := exclude (Ne.symm (e4.2.1 8 9 rfl)) h552
    have h554 : r4 9 = 3 := only3 (r4 9) h399 h553 h148
    have h555 : r4 10 ≠ 3 := exclude (Ne.symm (e4.2.1 9 10 rfl)) h554
    have h556 : r4 10 = 2 := only2 (r4 10) h535 h400 h555
    have h557 : r4 11 ≠ 2 := exclude (Ne.symm (e4.2.1 10 11 rfl)) h556
    have h558 : r4 11 = 3 := only3 (r4 11) h401 h151 h557
    have h559 : r4 12 ≠ 3 := exclude (Ne.symm (e4.2.1 11 12 rfl)) h558
    have h560 : r4 12 = 0 := only0 (r4 12) h402 h154 h559
    have h561 : r4 13 ≠ 0 := exclude (Ne.symm (e4.2.1 12 13 rfl)) h560
    have h562 : r4 13 = 3 := only3 (r4 13) h561 h537 h403
    have h563 : r3 13 ≠ 3 := exclude (e4.1 13) h562
    have h566 : r3 13 = 0 := only0 (r3 13) h200 h431 h563
    have h567 : r3 14 ≠ 0 := exclude (Ne.symm (e3.2.1 13 14 rfl)) h566
    have h568 : r3 14 = 3 := only3 (r3 14) h567 h202 h164
    have h569 : r2 14 ≠ 3 := exclude (e3.1 14) h568
    have h571 : r2 14 = 0 := only0 (r2 14) h235 h233 h569
    have h572 : r1 14 ≠ 0 := exclude (e2.1 14) h571
    have h573 : r1 1 = 3 := only3 (r1 1) h458 h205 h238
    have h574 : r1 2 ≠ 3 := exclude (Ne.symm (e1.2.1 1 2 rfl)) h573
    have h575 : r1 2 = 1 := only1 (r1 2) h207 h459 h574
    have h576 : r1 3 ≠ 1 := exclude (Ne.symm (e1.2.1 2 3 rfl)) h575
    have h577 : r1 3 = 3 := only3 (r1 3) h460 h576 h209
    have h578 : r1 4 ≠ 3 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h577
    have h579 : r1 4 = 1 := only1 (r1 4) h211 h461 h578
    have h580 : r1 5 ≠ 1 := exclude (Ne.symm (e1.2.1 4 5 rfl)) h579
    have h581 : r1 5 = 3 := only3 (r1 5) h462 h580 h213
    have h582 : r1 6 ≠ 3 := exclude (Ne.symm (e1.2.1 5 6 rfl)) h581
    have h583 : r1 6 = 1 := only1 (r1 6) h216 h463 h582
    have h584 : r1 7 ≠ 1 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h583
    have h585 : r1 7 = 3 := only3 (r1 7) h464 h584 h218
    have h586 : r1 8 ≠ 3 := exclude (Ne.symm (e1.2.1 7 8 rfl)) h585
    have h587 : r1 8 = 1 := only1 (r1 8) h220 h465 h586
    have h588 : r1 9 ≠ 1 := exclude (Ne.symm (e1.2.1 8 9 rfl)) h587
    have h589 : r1 9 = 3 := only3 (r1 9) h466 h588 h223
    have h590 : r1 10 ≠ 3 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h589
    have h591 : r1 10 = 1 := only1 (r1 10) h225 h467 h590
    have h592 : r1 11 ≠ 1 := exclude (Ne.symm (e1.2.1 10 11 rfl)) h591
    have h593 : r1 11 = 3 := only3 (r1 11) h468 h592 h228
    have h594 : r1 12 ≠ 3 := exclude (Ne.symm (e1.2.1 11 12 rfl)) h593
    have h595 : r1 12 = 1 := only1 (r1 12) h231 h469 h594
    have h596 : r1 13 ≠ 1 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h595
    have h597 : r1 13 = 3 := only3 (r1 13) h470 h596 h234
    have h598 : r1 14 ≠ 3 := exclude (Ne.symm (e1.2.1 13 14 rfl)) h597
    exact empty (r1 14) h572 h240 h471 h598

end three15

namespace three18

def mask (w : Full 18) : Prop :=
  w 0 = 0 ∧
  w 1 = 3 ∧
  w 2 = 2 ∧
  w 3 = 0 ∧
  w 5 = 1 ∧
  w 6 = 0 ∧
  w 8 = 2 ∧
  w 9 = 0 ∧
  w 11 = 1 ∧
  w 12 = 0 ∧
  w 15 = 0 ∧
  w 17 = 2

def retMask (w : Full 18) : Prop :=
  w 0 ≠ 2 ∧
  w 1 ≠ 1 ∧
  w 2 ≠ 0 ∧
  w 3 ≠ 1 ∧
  w 4 ≠ 3 ∧
  w 5 ≠ 0 ∧
  w 6 ≠ 2 ∧
  w 7 ≠ 3 ∧
  w 8 ≠ 0 ∧
  w 9 ≠ 1 ∧
  w 10 ≠ 3 ∧
  w 11 ≠ 0 ∧
  w 12 ≠ 2 ∧
  w 13 ≠ 3 ∧
  w 14 ≠ 0 ∧
  w 15 ≠ 2 ∧
  w 16 ≠ 3 ∧
  w 17 ≠ 0

theorem cut : Strip.Return.Cut (Grid.rect 18 3)
    Blocks.three18.a Blocks.three18.d Blocks.three18.z := by
  refine ⟨mask, retMask, ?_, ?_, ?_, ?_, ?_⟩
  -- three18/A
  · rintro dst ⟨src, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, last⟩
    change r7 = dst at last
    subst dst
    have h1 : r0 1 = 2 := e0.2.2.2 1 2 rfl
    have h4 : r1 1 ≠ 2 := exclude (Ne.symm (e1.1 1)) h1
    have h60 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h62 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h60
    have h64 : r1 2 = 1 := e1.2.2.2 2 1 rfl
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r2 1 ≠ 2 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h73
    have h77 : r2 2 = 0 := e2.2.2.2 2 0 rfl
    have h121 : r3 0 = 0 := e3.2.2.2 0 0 rfl
    have h123 : r3 1 ≠ 0 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h121
    have h125 : r3 2 = 2 := e3.2.2.2 2 2 rfl
    have h160 : r4 0 = 2 := e4.2.2.2 0 2 rfl
    have h162 : r4 1 ≠ 2 := exclude (Ne.symm (e4.2.1 0 1 rfl)) h160
    have h164 : r4 2 = 0 := e4.2.2.2 2 0 rfl
    have h170 : r5 0 = 0 := e5.2.2.2 0 0 rfl
    have h172 : r5 1 ≠ 0 := exclude (Ne.symm (e5.2.1 0 1 rfl)) h170
    have h174 : r5 2 = 2 := e5.2.2.2 2 2 rfl
    have h206 : r6 0 = 2 := e6.2.2.2 0 2 rfl
    have h208 : r6 1 ≠ 2 := exclude (Ne.symm (e6.2.1 0 1 rfl)) h206
    have h210 : r6 2 = 0 := e6.2.2.2 2 0 rfl
    have h240 : r7 0 = 0 := e7.2.2.2 0 0 rfl
    have h242 : r7 1 ≠ 0 := exclude (Ne.symm (e7.2.1 0 1 rfl)) h240
    have h243 : r7 2 = 2 := e7.2.2.2 2 2 rfl
    have h245 : r7 3 = 0 := e7.2.2.2 3 0 rfl
    have h247 : r7 5 = 1 := e7.2.2.2 5 1 rfl
    have h249 : r7 6 = 0 := e7.2.2.2 6 0 rfl
    have h251 : r7 8 = 2 := e7.2.2.2 8 2 rfl
    have h253 : r7 9 = 0 := e7.2.2.2 9 0 rfl
    have h255 : r7 11 = 1 := e7.2.2.2 11 1 rfl
    have h256 : r7 12 = 0 := e7.2.2.2 12 0 rfl
    have h260 : r7 15 = 0 := e7.2.2.2 15 0 rfl
    have h262 : r7 17 = 2 := e7.2.2.2 17 2 rfl
    have h287 : r1 1 ≠ 1 := exclude (e1.2.1 1 2 rfl) h64
    have h308 : r2 1 ≠ 0 := exclude (e2.2.1 1 2 rfl) h77
    have h340 : r3 1 ≠ 2 := exclude (e3.2.1 1 2 rfl) h125
    have h369 : r4 1 ≠ 0 := exclude (e4.2.1 1 2 rfl) h164
    have h384 : r5 1 ≠ 2 := exclude (e5.2.1 1 2 rfl) h174
    have h417 : r6 1 ≠ 0 := exclude (e6.2.1 1 2 rfl) h210
    have h443 : r7 1 ≠ 2 := exclude (e7.2.1 1 2 rfl) h243
    have h472 : r1 1 = 3 := only3 (r1 1) h62 h287 h4
    have h473 : r2 1 ≠ 3 := exclude (Ne.symm (e2.1 1)) h472
    have h475 : r2 1 = 1 := only1 (r2 1) h308 h75 h473
    have h476 : r3 1 ≠ 1 := exclude (Ne.symm (e3.1 1)) h475
    have h477 : r3 1 = 3 := only3 (r3 1) h123 h476 h340
    have h478 : r4 1 ≠ 3 := exclude (Ne.symm (e4.1 1)) h477
    have h479 : r4 1 = 1 := only1 (r4 1) h369 h162 h478
    have h480 : r5 1 ≠ 1 := exclude (Ne.symm (e5.1 1)) h479
    have h482 : r5 1 = 3 := only3 (r5 1) h172 h480 h384
    have h483 : r6 1 ≠ 3 := exclude (Ne.symm (e6.1 1)) h482
    have h484 : r6 1 = 1 := only1 (r6 1) h417 h208 h483
    have h485 : r7 1 ≠ 1 := exclude (Ne.symm (e7.1 1)) h484
    have h486 : r7 1 = 3 := only3 (r7 1) h242 h485 h443
    exact ⟨h240,
      h486,
      h243,
      h245,
      h247,
      h249,
      h251,
      h253,
      h255,
      h256,
      h260,
      h262⟩
  -- three18/D
  · rintro src dst known ⟨r0, e0, r1, e1, last⟩
    change r1 = dst at last
    subst dst
    have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
    have h3 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h5 : r0 1 ≠ 3 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h6 : r0 2 = 0 := e0.2.2.2 2 0 rfl
    have h44 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h46 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h44
    have h47 : r1 2 = 2 := e1.2.2.2 2 2 rfl
    have h49 : r1 3 = 0 := e1.2.2.2 3 0 rfl
    have h51 : r1 5 = 1 := e1.2.2.2 5 1 rfl
    have h53 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h55 : r1 8 = 2 := e1.2.2.2 8 2 rfl
    have h57 : r1 9 = 0 := e1.2.2.2 9 0 rfl
    have h59 : r1 11 = 1 := e1.2.2.2 11 1 rfl
    have h61 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h64 : r1 15 = 0 := e1.2.2.2 15 0 rfl
    have h66 : r1 17 = 2 := e1.2.2.2 17 2 rfl
    have h69 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h6
    have h98 : r1 1 ≠ 2 := exclude (e1.2.1 1 2 rfl) h47
    have h121 : r0 1 = 1 := only1 (r0 1) h69 h3 h5
    have h122 : r1 1 ≠ 1 := exclude (Ne.symm (e1.1 1)) h121
    have h123 : r1 1 = 3 := only3 (r1 1) h46 h122 h98
    exact ⟨h44,
      h123,
      h47,
      h49,
      h51,
      h53,
      h55,
      h57,
      h59,
      h61,
      h64,
      h66⟩
  -- three18/DZ
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, last⟩ stop
    change r2 = dst at last
    subst dst
    have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
    have h3 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h5 : r0 1 ≠ 3 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h6 : r0 2 = 0 := e0.2.2.2 2 0 rfl
    have h10 : r0 3 = 1 := e0.2.2.2 3 1 rfl
    have h11 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h10
    have h13 : r0 5 = 0 := e0.2.2.2 5 0 rfl
    have h17 : r0 6 = 2 := e0.2.2.2 6 2 rfl
    have h18 : r0 7 ≠ 2 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h17
    have h20 : r0 8 = 0 := e0.2.2.2 8 0 rfl
    have h24 : r0 9 = 1 := e0.2.2.2 9 1 rfl
    have h25 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h24
    have h27 : r0 11 = 0 := e0.2.2.2 11 0 rfl
    have h31 : r0 12 = 2 := e0.2.2.2 12 2 rfl
    have h32 : r0 13 ≠ 2 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h31
    have h34 : r0 14 = 0 := e0.2.2.2 14 0 rfl
    have h37 : r0 15 = 2 := e0.2.2.2 15 2 rfl
    have h38 : r0 16 ≠ 2 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h37
    have h40 : r0 17 = 0 := e0.2.2.2 17 0 rfl
    have h44 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h46 : r1 1 ≠ 0 := exclude (Ne.symm (e1.2.1 0 1 rfl)) h44
    have h48 : r1 2 = 2 := e1.2.2.2 2 2 rfl
    have h50 : r2 2 ≠ 2 := exclude (Ne.symm (e2.1 2)) h48
    have h51 : r1 3 = 0 := e1.2.2.2 3 0 rfl
    have h52 : r1 4 ≠ 0 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h51
    have h53 : r2 3 ≠ 0 := exclude (Ne.symm (e2.1 3)) h51
    have h54 : r1 5 = 1 := e1.2.2.2 5 1 rfl
    have h57 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h58 : r1 7 ≠ 0 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h57
    have h60 : r1 8 = 2 := e1.2.2.2 8 2 rfl
    have h63 : r1 9 = 0 := e1.2.2.2 9 0 rfl
    have h64 : r1 10 ≠ 0 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h63
    have h66 : r1 11 = 1 := e1.2.2.2 11 1 rfl
    have h69 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h70 : r1 13 ≠ 0 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h69
    have h72 : r1 14 = 2 := e1.2.2.2 14 2 rfl
    have h74 : r1 15 = 0 := e1.2.2.2 15 0 rfl
    have h75 : r1 16 ≠ 0 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h74
    have h77 : r1 17 = 2 := e1.2.2.2 17 2 rfl
    have h80 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h82 : r2 1 ≠ 2 := exclude (Ne.symm (e2.2.1 0 1 rfl)) h80
    have h83 : r2 1 ≠ 1 := stop 1
    have h84 : r2 2 ≠ 1 := stop 2
    have h85 : r2 3 ≠ 1 := stop 3
    have h86 : r2 4 ≠ 1 := stop 4
    have h87 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h88 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h90 : r2 7 ≠ 2 := exclude (Ne.symm (e2.2.1 6 7 rfl)) h88
    have h91 : r2 7 ≠ 1 := stop 7
    have h92 : r2 8 = 0 := e2.2.2.2 8 0 rfl
    have h94 : r2 9 = 2 := e2.2.2.2 9 2 rfl
    have h96 : r2 10 ≠ 2 := exclude (Ne.symm (e2.2.1 9 10 rfl)) h94
    have h97 : r2 10 ≠ 1 := stop 10
    have h98 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h99 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h101 : r2 13 ≠ 2 := exclude (Ne.symm (e2.2.1 12 13 rfl)) h99
    have h102 : r2 13 ≠ 1 := stop 13
    have h103 : r2 14 = 0 := e2.2.2.2 14 0 rfl
    have h105 : r2 15 = 2 := e2.2.2.2 15 2 rfl
    have h107 : r2 16 ≠ 2 := exclude (Ne.symm (e2.2.1 15 16 rfl)) h105
    have h108 : r2 16 ≠ 1 := stop 16
    have h109 : r2 17 = 0 := e2.2.2.2 17 0 rfl
    have h112 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h6
    have h117 : r0 4 ≠ 0 := exclude (e0.2.1 4 5 rfl) h13
    have h122 : r0 7 ≠ 0 := exclude (e0.2.1 7 8 rfl) h20
    have h127 : r0 10 ≠ 0 := exclude (e0.2.1 10 11 rfl) h27
    have h132 : r0 13 ≠ 0 := exclude (e0.2.1 13 14 rfl) h34
    have h138 : r0 16 ≠ 0 := exclude (e0.2.1 16 17 rfl) h40
    have h141 : r1 1 ≠ 2 := exclude (e1.2.1 1 2 rfl) h48
    have h145 : r1 4 ≠ 1 := exclude (e1.2.1 4 5 rfl) h54
    have h149 : r1 7 ≠ 2 := exclude (e1.2.1 7 8 rfl) h60
    have h153 : r1 10 ≠ 1 := exclude (e1.2.1 10 11 rfl) h66
    have h157 : r1 13 ≠ 2 := exclude (e1.2.1 13 14 rfl) h72
    have h162 : r1 16 ≠ 2 := exclude (e1.2.1 16 17 rfl) h77
    have h165 : r2 4 ≠ 0 := exclude (e2.2.1 4 5 rfl) h87
    have h169 : r2 7 ≠ 0 := exclude (e2.2.1 7 8 rfl) h92
    have h172 : r2 10 ≠ 0 := exclude (e2.2.1 10 11 rfl) h98
    have h176 : r2 13 ≠ 0 := exclude (e2.2.1 13 14 rfl) h103
    have h179 : r2 16 ≠ 0 := exclude (e2.2.1 16 17 rfl) h109
    have h181 : r0 1 = 1 := only1 (r0 1) h112 h3 h5
    have h182 : r1 1 ≠ 1 := exclude (Ne.symm (e1.1 1)) h181
    have h183 : r1 1 = 3 := only3 (r1 1) h46 h182 h141
    have h184 : r2 1 ≠ 3 := exclude (Ne.symm (e2.1 1)) h183
    have h185 : r2 1 = 0 := only0 (r2 1) h83 h82 h184
    have h186 : r2 2 ≠ 0 := exclude (Ne.symm (e2.2.1 1 2 rfl)) h185
    have h187 : r2 2 = 3 := only3 (r2 2) h186 h84 h50
    have h188 : r2 3 ≠ 3 := exclude (Ne.symm (e2.2.1 2 3 rfl)) h187
    have h189 : r2 3 = 2 := only2 (r2 3) h53 h85 h188
    have h190 : r2 4 ≠ 2 := exclude (Ne.symm (e2.2.1 3 4 rfl)) h189
    have h191 : r2 4 = 3 := only3 (r2 4) h165 h86 h190
    have h192 : r2 7 = 3 := only3 (r2 7) h169 h91 h90
    have h193 : r2 10 = 3 := only3 (r2 10) h172 h97 h96
    have h194 : r2 13 = 3 := only3 (r2 13) h176 h102 h101
    have h195 : r2 16 = 3 := only3 (r2 16) h179 h108 h107
    have h196 : r1 4 ≠ 3 := exclude (e2.1 4) h191
    have h197 : r1 7 ≠ 3 := exclude (e2.1 7) h192
    have h198 : r1 10 ≠ 3 := exclude (e2.1 10) h193
    have h199 : r1 13 ≠ 3 := exclude (e2.1 13) h194
    have h200 : r1 16 ≠ 3 := exclude (e2.1 16) h195
    have h201 : r1 4 = 2 := only2 (r1 4) h52 h145 h196
    have h202 : r1 7 = 1 := only1 (r1 7) h58 h149 h197
    have h203 : r1 10 = 2 := only2 (r1 10) h64 h153 h198
    have h204 : r1 13 = 1 := only1 (r1 13) h70 h157 h199
    have h205 : r1 16 = 1 := only1 (r1 16) h75 h162 h200
    have h206 : r0 4 ≠ 2 := exclude (e1.1 4) h201
    have h207 : r0 7 ≠ 1 := exclude (e1.1 7) h202
    have h208 : r0 10 ≠ 2 := exclude (e1.1 10) h203
    have h209 : r0 13 ≠ 1 := exclude (e1.1 13) h204
    have h210 : r0 16 ≠ 1 := exclude (e1.1 16) h205
    have h211 : r0 4 = 3 := only3 (r0 4) h117 h11 h206
    have h212 : r0 7 = 3 := only3 (r0 7) h122 h207 h18
    have h213 : r0 10 = 3 := only3 (r0 10) h127 h25 h208
    have h214 : r0 13 = 3 := only3 (r0 13) h132 h209 h32
    have h215 : r0 16 = 3 := only3 (r0 16) h138 h210 h38
    exact ⟨exclude (e0.1 0) h0,
      exclude (e0.1 1) h181,
      exclude (e0.1 2) h6,
      exclude (e0.1 3) h10,
      exclude (e0.1 4) h211,
      exclude (e0.1 5) h13,
      exclude (e0.1 6) h17,
      exclude (e0.1 7) h212,
      exclude (e0.1 8) h20,
      exclude (e0.1 9) h24,
      exclude (e0.1 10) h213,
      exclude (e0.1 11) h27,
      exclude (e0.1 12) h31,
      exclude (e0.1 13) h214,
      exclude (e0.1 14) h34,
      exclude (e0.1 15) h37,
      exclude (e0.1 16) h215,
      exclude (e0.1 17) h40⟩
  -- three18/returnD
  · rintro src dst known ⟨r0, e0, r1, e1, last⟩ far
    change r1 = dst at last
    subst dst
    have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
    have h3 : r0 1 ≠ 2 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h0
    have h5 : r0 1 ≠ 3 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h6 : r0 2 = 0 := e0.2.2.2 2 0 rfl
    have h10 : r0 3 = 1 := e0.2.2.2 3 1 rfl
    have h11 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h10
    have h13 : r0 5 = 0 := e0.2.2.2 5 0 rfl
    have h17 : r0 6 = 2 := e0.2.2.2 6 2 rfl
    have h18 : r0 7 ≠ 2 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h17
    have h20 : r0 8 = 0 := e0.2.2.2 8 0 rfl
    have h24 : r0 9 = 1 := e0.2.2.2 9 1 rfl
    have h25 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h24
    have h27 : r0 11 = 0 := e0.2.2.2 11 0 rfl
    have h31 : r0 12 = 2 := e0.2.2.2 12 2 rfl
    have h32 : r0 13 ≠ 2 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h31
    have h34 : r0 14 = 0 := e0.2.2.2 14 0 rfl
    have h37 : r0 15 = 2 := e0.2.2.2 15 2 rfl
    have h38 : r0 16 ≠ 2 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h37
    have h40 : r0 17 = 0 := e0.2.2.2 17 0 rfl
    have h50 : r1 3 = 0 := e1.2.2.2 3 0 rfl
    have h51 : r1 4 ≠ 0 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h50
    have h52 : r1 4 ≠ 3 := far.2.2.2.2.1
    have h53 : r1 5 = 1 := e1.2.2.2 5 1 rfl
    have h55 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h56 : r1 7 ≠ 0 := exclude (Ne.symm (e1.2.1 6 7 rfl)) h55
    have h57 : r1 7 ≠ 3 := far.2.2.2.2.2.2.2.1
    have h58 : r1 8 = 2 := e1.2.2.2 8 2 rfl
    have h60 : r1 9 = 0 := e1.2.2.2 9 0 rfl
    have h61 : r1 10 ≠ 0 := exclude (Ne.symm (e1.2.1 9 10 rfl)) h60
    have h62 : r1 10 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.1
    have h63 : r1 11 = 1 := e1.2.2.2 11 1 rfl
    have h65 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h66 : r1 13 ≠ 0 := exclude (Ne.symm (e1.2.1 12 13 rfl)) h65
    have h67 : r1 13 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h68 : r1 14 = 2 := e1.2.2.2 14 2 rfl
    have h69 : r1 15 = 0 := e1.2.2.2 15 0 rfl
    have h70 : r1 16 ≠ 0 := exclude (Ne.symm (e1.2.1 15 16 rfl)) h69
    have h71 : r1 16 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h72 : r1 17 = 2 := e1.2.2.2 17 2 rfl
    have h75 : r0 1 ≠ 0 := exclude (e0.2.1 1 2 rfl) h6
    have h80 : r0 4 ≠ 0 := exclude (e0.2.1 4 5 rfl) h13
    have h85 : r0 7 ≠ 0 := exclude (e0.2.1 7 8 rfl) h20
    have h90 : r0 10 ≠ 0 := exclude (e0.2.1 10 11 rfl) h27
    have h95 : r0 13 ≠ 0 := exclude (e0.2.1 13 14 rfl) h34
    have h101 : r0 16 ≠ 0 := exclude (e0.2.1 16 17 rfl) h40
    have h108 : r1 4 ≠ 1 := exclude (e1.2.1 4 5 rfl) h53
    have h112 : r1 7 ≠ 2 := exclude (e1.2.1 7 8 rfl) h58
    have h116 : r1 10 ≠ 1 := exclude (e1.2.1 10 11 rfl) h63
    have h120 : r1 13 ≠ 2 := exclude (e1.2.1 13 14 rfl) h68
    have h125 : r1 16 ≠ 2 := exclude (e1.2.1 16 17 rfl) h72
    have h127 : r0 1 = 1 := only1 (r0 1) h75 h3 h5
    have h129 : r1 4 = 2 := only2 (r1 4) h51 h108 h52
    have h130 : r1 7 = 1 := only1 (r1 7) h56 h112 h57
    have h131 : r1 10 = 2 := only2 (r1 10) h61 h116 h62
    have h132 : r1 13 = 1 := only1 (r1 13) h66 h120 h67
    have h133 : r1 16 = 1 := only1 (r1 16) h70 h125 h71
    have h134 : r0 4 ≠ 2 := exclude (e1.1 4) h129
    have h135 : r0 7 ≠ 1 := exclude (e1.1 7) h130
    have h136 : r0 10 ≠ 2 := exclude (e1.1 10) h131
    have h137 : r0 13 ≠ 1 := exclude (e1.1 13) h132
    have h138 : r0 16 ≠ 1 := exclude (e1.1 16) h133
    have h139 : r0 4 = 3 := only3 (r0 4) h80 h11 h134
    have h140 : r0 7 = 3 := only3 (r0 7) h85 h135 h18
    have h141 : r0 10 = 3 := only3 (r0 10) h90 h25 h136
    have h142 : r0 13 = 3 := only3 (r0 13) h95 h137 h32
    have h143 : r0 16 = 3 := only3 (r0 16) h101 h138 h38
    exact ⟨exclude (e0.1 0) h0,
      exclude (e0.1 1) h127,
      exclude (e0.1 2) h6,
      exclude (e0.1 3) h10,
      exclude (e0.1 4) h139,
      exclude (e0.1 5) h13,
      exclude (e0.1 6) h17,
      exclude (e0.1 7) h140,
      exclude (e0.1 8) h20,
      exclude (e0.1 9) h24,
      exclude (e0.1 10) h141,
      exclude (e0.1 11) h27,
      exclude (e0.1 12) h31,
      exclude (e0.1 13) h142,
      exclude (e0.1 14) h34,
      exclude (e0.1 15) h37,
      exclude (e0.1 16) h143,
      exclude (e0.1 17) h40⟩
  -- three18/returnA
  · rintro dst ⟨src, init, r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, r6, e6, r7, e7, last⟩ far
    change r7 = dst at last
    subst dst
    have h5 : r0 2 = 0 := e0.2.2.2 2 0 rfl
    have h7 : r0 3 ≠ 0 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h5
    have h9 : r0 3 ≠ 1 := exclude (Ne.symm (e0.1 3)) (init 3)
    have h10 : r0 4 ≠ 1 := exclude (Ne.symm (e0.1 4)) (init 4)
    have h11 : r0 5 = 2 := e0.2.2.2 5 2 rfl
    have h14 : r1 5 ≠ 2 := exclude (Ne.symm (e1.1 5)) h11
    have h15 : r0 6 = 0 := e0.2.2.2 6 0 rfl
    have h18 : r1 6 ≠ 0 := exclude (Ne.symm (e1.1 6)) h15
    have h19 : r0 7 = 2 := e0.2.2.2 7 2 rfl
    have h22 : r1 7 ≠ 2 := exclude (Ne.symm (e1.1 7)) h19
    have h23 : r0 8 = 0 := e0.2.2.2 8 0 rfl
    have h26 : r1 8 ≠ 0 := exclude (Ne.symm (e1.1 8)) h23
    have h27 : r0 9 = 2 := e0.2.2.2 9 2 rfl
    have h30 : r1 9 ≠ 2 := exclude (Ne.symm (e1.1 9)) h27
    have h31 : r0 10 = 0 := e0.2.2.2 10 0 rfl
    have h34 : r1 10 ≠ 0 := exclude (Ne.symm (e1.1 10)) h31
    have h35 : r0 11 = 2 := e0.2.2.2 11 2 rfl
    have h38 : r1 11 ≠ 2 := exclude (Ne.symm (e1.1 11)) h35
    have h39 : r0 12 = 0 := e0.2.2.2 12 0 rfl
    have h42 : r1 12 ≠ 0 := exclude (Ne.symm (e1.1 12)) h39
    have h43 : r0 13 = 2 := e0.2.2.2 13 2 rfl
    have h46 : r1 13 ≠ 2 := exclude (Ne.symm (e1.1 13)) h43
    have h47 : r0 14 = 0 := e0.2.2.2 14 0 rfl
    have h50 : r1 14 ≠ 0 := exclude (Ne.symm (e1.1 14)) h47
    have h51 : r0 15 = 2 := e0.2.2.2 15 2 rfl
    have h54 : r1 15 ≠ 2 := exclude (Ne.symm (e1.1 15)) h51
    have h55 : r0 16 = 0 := e0.2.2.2 16 0 rfl
    have h58 : r1 16 ≠ 0 := exclude (Ne.symm (e1.1 16)) h55
    have h67 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h68 : r1 4 ≠ 2 := exclude (Ne.symm (e1.2.1 3 4 rfl)) h67
    have h70 : r1 17 = 2 := e1.2.2.2 17 2 rfl
    have h80 : r2 3 = 1 := e2.2.2.2 3 1 rfl
    have h81 : r2 4 ≠ 1 := exclude (Ne.symm (e2.2.1 3 4 rfl)) h80
    have h83 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h86 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h89 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h92 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h95 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h98 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h101 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h104 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h107 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h110 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h113 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h116 : r2 16 = 1 := e2.2.2.2 16 1 rfl
    have h119 : r2 17 = 0 := e2.2.2.2 17 0 rfl
    have h120 : r3 17 ≠ 0 := exclude (Ne.symm (e3.1 17)) h119
    have h128 : r3 3 = 0 := e3.2.2.2 3 0 rfl
    have h129 : r3 4 ≠ 0 := exclude (Ne.symm (e3.2.1 3 4 rfl)) h128
    have h131 : r3 5 = 1 := e3.2.2.2 5 1 rfl
    have h133 : r4 5 ≠ 1 := exclude (Ne.symm (e4.1 5)) h131
    have h134 : r3 6 = 0 := e3.2.2.2 6 0 rfl
    have h135 : r4 6 ≠ 0 := exclude (Ne.symm (e4.1 6)) h134
    have h136 : r3 7 = 1 := e3.2.2.2 7 1 rfl
    have h138 : r4 7 ≠ 1 := exclude (Ne.symm (e4.1 7)) h136
    have h139 : r3 8 = 0 := e3.2.2.2 8 0 rfl
    have h140 : r4 8 ≠ 0 := exclude (Ne.symm (e4.1 8)) h139
    have h141 : r3 9 = 2 := e3.2.2.2 9 2 rfl
    have h142 : r4 9 ≠ 2 := exclude (Ne.symm (e4.1 9)) h141
    have h143 : r3 10 = 1 := e3.2.2.2 10 1 rfl
    have h145 : r4 10 ≠ 1 := exclude (Ne.symm (e4.1 10)) h143
    have h146 : r3 11 = 2 := e3.2.2.2 11 2 rfl
    have h147 : r4 11 ≠ 2 := exclude (Ne.symm (e4.1 11)) h146
    have h148 : r3 12 = 0 := e3.2.2.2 12 0 rfl
    have h149 : r4 12 ≠ 0 := exclude (Ne.symm (e4.1 12)) h148
    have h150 : r3 13 = 2 := e3.2.2.2 13 2 rfl
    have h151 : r4 13 ≠ 2 := exclude (Ne.symm (e4.1 13)) h150
    have h152 : r3 14 = 0 := e3.2.2.2 14 0 rfl
    have h153 : r4 14 ≠ 0 := exclude (Ne.symm (e4.1 14)) h152
    have h154 : r3 15 = 1 := e3.2.2.2 15 1 rfl
    have h155 : r4 15 ≠ 1 := exclude (Ne.symm (e4.1 15)) h154
    have h156 : r3 16 = 2 := e3.2.2.2 16 2 rfl
    have h157 : r3 17 ≠ 2 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h156
    have h158 : r4 16 ≠ 2 := exclude (Ne.symm (e4.1 16)) h156
    have h159 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
    have h166 : r4 3 = 2 := e4.2.2.2 3 2 rfl
    have h167 : r4 4 ≠ 2 := exclude (Ne.symm (e4.2.1 3 4 rfl)) h166
    have h169 : r4 17 ≠ 1 := e4.2.2.1 17 (by decide)
    have h176 : r5 3 = 0 := e5.2.2.2 3 0 rfl
    have h177 : r5 4 ≠ 0 := exclude (Ne.symm (e5.2.1 3 4 rfl)) h176
    have h179 : r5 5 = 2 := e5.2.2.2 5 2 rfl
    have h182 : r5 6 = 1 := e5.2.2.2 6 1 rfl
    have h183 : r5 7 ≠ 1 := exclude (Ne.symm (e5.2.1 6 7 rfl)) h182
    have h185 : r5 8 = 2 := e5.2.2.2 8 2 rfl
    have h188 : r5 9 = 0 := e5.2.2.2 9 0 rfl
    have h189 : r5 10 ≠ 0 := exclude (Ne.symm (e5.2.1 9 10 rfl)) h188
    have h191 : r5 11 = 1 := e5.2.2.2 11 1 rfl
    have h194 : r5 12 = 2 := e5.2.2.2 12 2 rfl
    have h195 : r5 13 ≠ 2 := exclude (Ne.symm (e5.2.1 12 13 rfl)) h194
    have h197 : r5 14 = 1 := e5.2.2.2 14 1 rfl
    have h200 : r5 15 = 0 := e5.2.2.2 15 0 rfl
    have h201 : r5 16 ≠ 0 := exclude (Ne.symm (e5.2.1 15 16 rfl)) h200
    have h203 : r5 17 = 2 := e5.2.2.2 17 2 rfl
    have h212 : r6 3 = 1 := e6.2.2.2 3 1 rfl
    have h213 : r6 4 ≠ 1 := exclude (Ne.symm (e6.2.1 3 4 rfl)) h212
    have h215 : r6 5 = 0 := e6.2.2.2 5 0 rfl
    have h218 : r6 6 = 2 := e6.2.2.2 6 2 rfl
    have h219 : r6 7 ≠ 2 := exclude (Ne.symm (e6.2.1 6 7 rfl)) h218
    have h221 : r6 8 = 0 := e6.2.2.2 8 0 rfl
    have h223 : r6 9 = 1 := e6.2.2.2 9 1 rfl
    have h224 : r6 10 ≠ 1 := exclude (Ne.symm (e6.2.1 9 10 rfl)) h223
    have h226 : r6 11 = 0 := e6.2.2.2 11 0 rfl
    have h229 : r6 12 = 1 := e6.2.2.2 12 1 rfl
    have h230 : r6 13 ≠ 1 := exclude (Ne.symm (e6.2.1 12 13 rfl)) h229
    have h232 : r6 14 = 0 := e6.2.2.2 14 0 rfl
    have h234 : r6 15 = 2 := e6.2.2.2 15 2 rfl
    have h235 : r6 16 ≠ 2 := exclude (Ne.symm (e6.2.1 15 16 rfl)) h234
    have h237 : r6 17 = 0 := e6.2.2.2 17 0 rfl
    have h246 : r7 3 = 0 := e7.2.2.2 3 0 rfl
    have h247 : r7 4 ≠ 0 := exclude (Ne.symm (e7.2.1 3 4 rfl)) h246
    have h248 : r7 4 ≠ 3 := far.2.2.2.2.1
    have h249 : r7 5 = 1 := e7.2.2.2 5 1 rfl
    have h251 : r7 6 = 0 := e7.2.2.2 6 0 rfl
    have h252 : r7 7 ≠ 0 := exclude (Ne.symm (e7.2.1 6 7 rfl)) h251
    have h253 : r7 7 ≠ 3 := far.2.2.2.2.2.2.2.1
    have h254 : r7 8 = 2 := e7.2.2.2 8 2 rfl
    have h256 : r7 9 = 0 := e7.2.2.2 9 0 rfl
    have h257 : r7 10 ≠ 0 := exclude (Ne.symm (e7.2.1 9 10 rfl)) h256
    have h258 : r7 10 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.1
    have h259 : r7 11 = 1 := e7.2.2.2 11 1 rfl
    have h260 : r7 12 = 0 := e7.2.2.2 12 0 rfl
    have h262 : r7 13 ≠ 0 := exclude (Ne.symm (e7.2.1 12 13 rfl)) h260
    have h263 : r7 13 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h264 : r7 14 = 1 := e7.2.2.2 14 1 rfl
    have h266 : r7 15 = 0 := e7.2.2.2 15 0 rfl
    have h267 : r7 16 ≠ 0 := exclude (Ne.symm (e7.2.1 15 16 rfl)) h266
    have h268 : r7 16 ≠ 3 := far.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h269 : r7 17 = 2 := e7.2.2.2 17 2 rfl
    have h276 : r0 3 ≠ 2 := exclude (e1.1 3) h67
    have h277 : r0 4 ≠ 2 := exclude (e0.2.1 4 5 rfl) h11
    have h299 : r1 5 ≠ 0 := exclude (e2.1 5) h83
    have h300 : r1 6 ≠ 2 := exclude (e2.1 6) h86
    have h301 : r1 7 ≠ 0 := exclude (e2.1 7) h89
    have h302 : r1 8 ≠ 2 := exclude (e2.1 8) h92
    have h303 : r1 9 ≠ 0 := exclude (e2.1 9) h95
    have h304 : r1 10 ≠ 2 := exclude (e2.1 10) h98
    have h305 : r1 11 ≠ 0 := exclude (e2.1 11) h101
    have h306 : r1 12 ≠ 2 := exclude (e2.1 12) h104
    have h307 : r1 13 ≠ 0 := exclude (e2.1 13) h107
    have h308 : r1 14 ≠ 2 := exclude (e2.1 14) h110
    have h309 : r1 15 ≠ 0 := exclude (e2.1 15) h113
    have h310 : r1 16 ≠ 1 := exclude (e2.1 16) h116
    have h311 : r1 16 ≠ 2 := exclude (e1.2.1 16 17 rfl) h70
    have h319 : r2 4 ≠ 0 := exclude (e2.2.1 4 5 rfl) h83
    have h351 : r3 4 ≠ 1 := exclude (e3.2.1 4 5 rfl) h131
    have h373 : r3 17 = 3 := only3 (r3 17) h120 h159 h157
    have h374 : r4 17 ≠ 3 := exclude (Ne.symm (e4.1 17)) h373
    have h381 : r4 5 ≠ 2 := exclude (e5.1 5) h179
    have h382 : r4 6 ≠ 1 := exclude (e5.1 6) h182
    have h383 : r4 8 ≠ 2 := exclude (e5.1 8) h185
    have h384 : r4 9 ≠ 0 := exclude (e5.1 9) h188
    have h385 : r4 11 ≠ 1 := exclude (e5.1 11) h191
    have h386 : r4 12 ≠ 2 := exclude (e5.1 12) h194
    have h387 : r4 14 ≠ 1 := exclude (e5.1 14) h197
    have h388 : r4 15 ≠ 0 := exclude (e5.1 15) h200
    have h389 : r4 17 ≠ 2 := exclude (e5.1 17) h203
    have h396 : r5 4 ≠ 2 := exclude (e5.2.1 4 5 rfl) h179
    have h402 : r5 7 ≠ 2 := exclude (e5.2.1 7 8 rfl) h185
    have h408 : r5 10 ≠ 1 := exclude (e5.2.1 10 11 rfl) h191
    have h414 : r5 13 ≠ 1 := exclude (e5.2.1 13 14 rfl) h197
    have h420 : r5 16 ≠ 2 := exclude (e5.2.1 16 17 rfl) h203
    have h429 : r6 4 ≠ 0 := exclude (e6.2.1 4 5 rfl) h215
    have h433 : r6 7 ≠ 0 := exclude (e6.2.1 7 8 rfl) h221
    have h438 : r6 10 ≠ 0 := exclude (e6.2.1 10 11 rfl) h226
    have h442 : r6 13 ≠ 0 := exclude (e6.2.1 13 14 rfl) h232
    have h447 : r6 16 ≠ 0 := exclude (e6.2.1 16 17 rfl) h237
    have h454 : r7 4 ≠ 1 := exclude (e7.2.1 4 5 rfl) h249
    have h458 : r7 7 ≠ 2 := exclude (e7.2.1 7 8 rfl) h254
    have h462 : r7 10 ≠ 1 := exclude (e7.2.1 10 11 rfl) h259
    have h466 : r7 13 ≠ 1 := exclude (e7.2.1 13 14 rfl) h264
    have h470 : r7 16 ≠ 2 := exclude (e7.2.1 16 17 rfl) h269
    have h473 : r0 3 = 3 := only3 (r0 3) h7 h9 h276
    have h474 : r0 4 ≠ 3 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h473
    have h475 : r0 4 = 0 := only0 (r0 4) h10 h277 h474
    have h476 : r1 4 ≠ 0 := exclude (Ne.symm (e1.1 4)) h475
    have h480 : r1 16 = 3 := only3 (r1 16) h58 h310 h311
    have h487 : r4 17 = 0 := only0 (r4 17) h169 h389 h374
    have h492 : r7 4 = 2 := only2 (r7 4) h247 h454 h248
    have h493 : r7 7 = 1 := only1 (r7 7) h252 h458 h253
    have h494 : r7 10 = 2 := only2 (r7 10) h257 h462 h258
    have h495 : r7 13 = 2 := only2 (r7 13) h262 h466 h263
    have h496 : r7 16 = 1 := only1 (r7 16) h267 h470 h268
    have h497 : r1 15 ≠ 3 := exclude (e1.2.1 15 16 rfl) h480
    have h498 : r4 16 ≠ 0 := exclude (e4.2.1 16 17 rfl) h487
    have h499 : r6 4 ≠ 2 := exclude (e7.1 4) h492
    have h500 : r6 7 ≠ 1 := exclude (e7.1 7) h493
    have h501 : r6 10 ≠ 2 := exclude (e7.1 10) h494
    have h502 : r6 13 ≠ 2 := exclude (e7.1 13) h495
    have h503 : r6 16 ≠ 1 := exclude (e7.1 16) h496
    have h504 : r1 15 = 1 := only1 (r1 15) h309 h54 h497
    have h505 : r6 4 = 3 := only3 (r6 4) h429 h213 h499
    have h506 : r6 7 = 3 := only3 (r6 7) h433 h500 h219
    have h507 : r6 10 = 3 := only3 (r6 10) h438 h224 h501
    have h508 : r6 13 = 3 := only3 (r6 13) h442 h230 h502
    have h509 : r6 16 = 3 := only3 (r6 16) h447 h503 h235
    have h510 : r1 14 ≠ 1 := exclude (e1.2.1 14 15 rfl) h504
    have h511 : r5 4 ≠ 3 := exclude (e6.1 4) h505
    have h512 : r5 7 ≠ 3 := exclude (e6.1 7) h506
    have h513 : r5 10 ≠ 3 := exclude (e6.1 10) h507
    have h514 : r5 13 ≠ 3 := exclude (e6.1 13) h508
    have h515 : r5 16 ≠ 3 := exclude (e6.1 16) h509
    have h516 : r1 14 = 3 := only3 (r1 14) h50 h510 h308
    have h517 : r5 4 = 1 := only1 (r5 4) h177 h396 h511
    have h518 : r5 7 = 0 := only0 (r5 7) h183 h402 h512
    have h519 : r5 10 = 2 := only2 (r5 10) h189 h408 h513
    have h520 : r5 13 = 0 := only0 (r5 13) h414 h195 h514
    have h521 : r5 16 = 1 := only1 (r5 16) h201 h420 h515
    have h522 : r1 13 ≠ 3 := exclude (e1.2.1 13 14 rfl) h516
    have h523 : r4 4 ≠ 1 := exclude (e5.1 4) h517
    have h524 : r4 7 ≠ 0 := exclude (e5.1 7) h518
    have h525 : r4 10 ≠ 2 := exclude (e5.1 10) h519
    have h526 : r4 13 ≠ 0 := exclude (e5.1 13) h520
    have h527 : r4 16 ≠ 1 := exclude (e5.1 16) h521
    have h528 : r1 13 = 1 := only1 (r1 13) h307 h46 h522
    have h529 : r4 16 = 3 := only3 (r4 16) h498 h527 h158
    have h530 : r1 12 ≠ 1 := exclude (e1.2.1 12 13 rfl) h528
    have h531 : r4 15 ≠ 3 := exclude (e4.2.1 15 16 rfl) h529
    have h532 : r1 12 = 3 := only3 (r1 12) h42 h530 h306
    have h533 : r4 15 = 2 := only2 (r4 15) h388 h155 h531
    have h534 : r1 11 ≠ 3 := exclude (e1.2.1 11 12 rfl) h532
    have h535 : r4 14 ≠ 2 := exclude (e4.2.1 14 15 rfl) h533
    have h536 : r1 11 = 1 := only1 (r1 11) h305 h38 h534
    have h537 : r4 14 = 3 := only3 (r4 14) h153 h387 h535
    have h538 : r1 10 ≠ 1 := exclude (e1.2.1 10 11 rfl) h536
    have h539 : r4 13 ≠ 3 := exclude (e4.2.1 13 14 rfl) h537
    have h540 : r1 10 = 3 := only3 (r1 10) h34 h538 h304
    have h541 : r4 13 = 1 := only1 (r4 13) h526 h151 h539
    have h542 : r1 9 ≠ 3 := exclude (e1.2.1 9 10 rfl) h540
    have h543 : r4 12 ≠ 1 := exclude (e4.2.1 12 13 rfl) h541
    have h544 : r1 9 = 1 := only1 (r1 9) h303 h30 h542
    have h545 : r4 12 = 3 := only3 (r4 12) h149 h543 h386
    have h546 : r1 8 ≠ 1 := exclude (e1.2.1 8 9 rfl) h544
    have h547 : r4 11 ≠ 3 := exclude (e4.2.1 11 12 rfl) h545
    have h548 : r1 8 = 3 := only3 (r1 8) h26 h546 h302
    have h549 : r4 11 = 0 := only0 (r4 11) h385 h147 h547
    have h550 : r1 7 ≠ 3 := exclude (e1.2.1 7 8 rfl) h548
    have h551 : r4 10 ≠ 0 := exclude (e4.2.1 10 11 rfl) h549
    have h552 : r1 7 = 1 := only1 (r1 7) h301 h22 h550
    have h553 : r4 10 = 3 := only3 (r4 10) h551 h145 h525
    have h554 : r1 6 ≠ 1 := exclude (e1.2.1 6 7 rfl) h552
    have h555 : r4 9 ≠ 3 := exclude (e4.2.1 9 10 rfl) h553
    have h556 : r1 6 = 3 := only3 (r1 6) h18 h554 h300
    have h557 : r4 9 = 1 := only1 (r4 9) h384 h142 h555
    have h558 : r1 5 ≠ 3 := exclude (e1.2.1 5 6 rfl) h556
    have h559 : r4 8 ≠ 1 := exclude (e4.2.1 8 9 rfl) h557
    have h560 : r1 5 = 1 := only1 (r1 5) h299 h14 h558
    have h561 : r4 8 = 3 := only3 (r4 8) h140 h559 h383
    have h562 : r1 4 ≠ 1 := exclude (e1.2.1 4 5 rfl) h560
    have h563 : r4 7 ≠ 3 := exclude (e4.2.1 7 8 rfl) h561
    have h564 : r1 4 = 3 := only3 (r1 4) h476 h562 h68
    have h565 : r2 4 ≠ 3 := exclude (Ne.symm (e2.1 4)) h564
    have h566 : r2 4 = 2 := only2 (r2 4) h319 h81 h565
    have h567 : r3 4 ≠ 2 := exclude (Ne.symm (e3.1 4)) h566
    have h568 : r3 4 = 3 := only3 (r3 4) h129 h351 h567
    have h569 : r4 4 ≠ 3 := exclude (Ne.symm (e4.1 4)) h568
    have h570 : r4 4 = 0 := only0 (r4 4) h523 h167 h569
    have h571 : r4 5 ≠ 0 := exclude (Ne.symm (e4.2.1 4 5 rfl)) h570
    have h572 : r4 5 = 3 := only3 (r4 5) h571 h133 h381
    have h573 : r4 6 ≠ 3 := exclude (Ne.symm (e4.2.1 5 6 rfl)) h572
    have h574 : r4 6 = 2 := only2 (r4 6) h135 h382 h573
    have h575 : r4 7 ≠ 2 := exclude (Ne.symm (e4.2.1 6 7 rfl)) h574
    exact empty (r4 7) h524 h138 h575 h563

end three18

namespace comb18r0

def mask (w : Full 18) : Prop :=
  w 0 = 2 ∧
  w 1 = 0 ∧
  w 2 = 2 ∧
  w 3 = 0 ∧
  w 4 = 2 ∧
  w 5 = 0 ∧
  w 6 = 2 ∧
  w 7 = 0 ∧
  w 8 = 2 ∧
  w 9 = 0 ∧
  w 10 = 2 ∧
  w 11 = 0 ∧
  w 12 = 2 ∧
  w 13 = 0 ∧
  w 14 = 2 ∧
  w 15 = 0 ∧
  w 16 = 2 ∧
  w 17 = 0

theorem cut : Strip.Return.Cut (Grid.rect 18 2)
    Blocks.comb18r0.a Blocks.comb18r0.d Blocks.comb18r0.z := by
  refine Strip.Return.Cut.forward mask ?_ ?_ ?_
  -- comb18r0/A
  · rintro dst ⟨src, init, r0, e0, last⟩
    change r0 = dst at last
    subst dst
    have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
    have h3 : r0 1 = 0 := e0.2.2.2 1 0 rfl
    have h6 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h9 : r0 3 = 0 := e0.2.2.2 3 0 rfl
    have h12 : r0 4 = 2 := e0.2.2.2 4 2 rfl
    have h15 : r0 5 = 0 := e0.2.2.2 5 0 rfl
    have h18 : r0 6 = 2 := e0.2.2.2 6 2 rfl
    have h21 : r0 7 = 0 := e0.2.2.2 7 0 rfl
    have h24 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h27 : r0 9 = 0 := e0.2.2.2 9 0 rfl
    have h30 : r0 10 = 2 := e0.2.2.2 10 2 rfl
    have h33 : r0 11 = 0 := e0.2.2.2 11 0 rfl
    have h36 : r0 12 = 2 := e0.2.2.2 12 2 rfl
    have h39 : r0 13 = 0 := e0.2.2.2 13 0 rfl
    have h42 : r0 14 = 2 := e0.2.2.2 14 2 rfl
    have h45 : r0 15 = 0 := e0.2.2.2 15 0 rfl
    have h48 : r0 16 = 2 := e0.2.2.2 16 2 rfl
    have h51 : r0 17 = 0 := e0.2.2.2 17 0 rfl
    exact ⟨h0,
      h3,
      h6,
      h9,
      h12,
      h15,
      h18,
      h21,
      h24,
      h27,
      h30,
      h33,
      h36,
      h39,
      h42,
      h45,
      h48,
      h51⟩
  -- comb18r0/D
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, last⟩
    change r2 = dst at last
    subst dst
    have h0 : r0 0 ≠ 1 := e0.2.2.1 0 (by decide)
    have h1 : r0 0 ≠ 2 := exclude (Ne.symm (e0.1 0)) known.1
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h3 : r0 2 ≠ 2 := exclude (Ne.symm (e0.1 2)) known.2.2.1
    have h4 : r0 3 ≠ 0 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h5 : r0 4 ≠ 2 := exclude (Ne.symm (e0.1 4)) known.2.2.2.2.1
    have h6 : r0 5 ≠ 0 := exclude (Ne.symm (e0.1 5)) known.2.2.2.2.2.1
    have h7 : r0 6 ≠ 2 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h8 : r0 7 ≠ 0 := exclude (Ne.symm (e0.1 7)) known.2.2.2.2.2.2.2.1
    have h9 : r0 8 ≠ 2 := exclude (Ne.symm (e0.1 8)) known.2.2.2.2.2.2.2.2.1
    have h10 : r0 9 ≠ 0 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h11 : r0 10 ≠ 2 := exclude (Ne.symm (e0.1 10)) known.2.2.2.2.2.2.2.2.2.2.1
    have h12 : r0 11 ≠ 0 := exclude (Ne.symm (e0.1 11)) known.2.2.2.2.2.2.2.2.2.2.2.1
    have h13 : r0 12 ≠ 2 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14 : r0 13 ≠ 0 := exclude (Ne.symm (e0.1 13)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15 : r0 14 ≠ 2 := exclude (Ne.symm (e0.1 14)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 : r0 15 ≠ 0 := exclude (Ne.symm (e0.1 15)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17 : r0 16 ≠ 2 := exclude (Ne.symm (e0.1 16)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h18 : r0 17 ≠ 1 := e0.2.2.1 17 (by decide)
    have h19 : r0 17 ≠ 0 := exclude (Ne.symm (e0.1 17)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h20 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h30 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h33 : r1 4 = 0 := e1.2.2.2 4 0 rfl
    have h36 : r1 5 = 2 := e1.2.2.2 5 2 rfl
    have h39 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h42 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h45 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h48 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h51 : r1 10 = 0 := e1.2.2.2 10 0 rfl
    have h54 : r1 11 = 2 := e1.2.2.2 11 2 rfl
    have h57 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h60 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h63 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h66 : r1 15 = 2 := e1.2.2.2 15 2 rfl
    have h69 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h69
    have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h76 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h77 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h78 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h79 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h80 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h81 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h82 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h83 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h84 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h85 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h86 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h87 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h88 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h89 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h90 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h91 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h90
    have h92 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h93 : r0 0 ≠ 0 := exclude (e1.1 0) h20
    have h94 : r0 1 ≠ 2 := exclude (e1.1 1) h24
    have h95 : r0 2 ≠ 0 := exclude (e1.1 2) h27
    have h96 : r0 3 ≠ 2 := exclude (e1.1 3) h30
    have h97 : r0 4 ≠ 0 := exclude (e1.1 4) h33
    have h98 : r0 5 ≠ 2 := exclude (e1.1 5) h36
    have h99 : r0 6 ≠ 0 := exclude (e1.1 6) h39
    have h100 : r0 7 ≠ 2 := exclude (e1.1 7) h42
    have h101 : r0 8 ≠ 0 := exclude (e1.1 8) h45
    have h102 : r0 9 ≠ 2 := exclude (e1.1 9) h48
    have h103 : r0 10 ≠ 0 := exclude (e1.1 10) h51
    have h104 : r0 11 ≠ 2 := exclude (e1.1 11) h54
    have h105 : r0 12 ≠ 0 := exclude (e1.1 12) h57
    have h106 : r0 13 ≠ 2 := exclude (e1.1 13) h60
    have h107 : r0 14 ≠ 0 := exclude (e1.1 14) h63
    have h108 : r0 15 ≠ 2 := exclude (e1.1 15) h66
    have h109 : r0 16 ≠ 0 := exclude (e1.1 16) h69
    have h177 : r0 0 = 3 := only3 (r0 0) h93 h0 h1
    have h178 : r0 1 ≠ 3 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h177
    have h179 : r0 1 = 1 := only1 (r0 1) h2 h94 h178
    have h180 : r0 2 ≠ 1 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h179
    have h181 : r0 2 = 3 := only3 (r0 2) h95 h180 h3
    have h182 : r0 3 ≠ 3 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h181
    have h183 : r0 3 = 1 := only1 (r0 3) h4 h96 h182
    have h184 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h183
    have h185 : r0 4 = 3 := only3 (r0 4) h97 h184 h5
    have h186 : r0 5 ≠ 3 := exclude (Ne.symm (e0.2.1 4 5 rfl)) h185
    have h187 : r0 5 = 1 := only1 (r0 5) h6 h98 h186
    have h188 : r0 6 ≠ 1 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h187
    have h189 : r0 6 = 3 := only3 (r0 6) h99 h188 h7
    have h190 : r0 7 ≠ 3 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h189
    have h191 : r0 7 = 1 := only1 (r0 7) h8 h100 h190
    have h192 : r0 8 ≠ 1 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h191
    have h193 : r0 8 = 3 := only3 (r0 8) h101 h192 h9
    have h194 : r0 9 ≠ 3 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h193
    have h195 : r0 9 = 1 := only1 (r0 9) h10 h102 h194
    have h196 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h195
    have h197 : r0 10 = 3 := only3 (r0 10) h103 h196 h11
    have h198 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h197
    have h199 : r0 11 = 1 := only1 (r0 11) h12 h104 h198
    have h200 : r0 12 ≠ 1 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h199
    have h201 : r0 12 = 3 := only3 (r0 12) h105 h200 h13
    have h202 : r0 13 ≠ 3 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h201
    have h203 : r0 13 = 1 := only1 (r0 13) h14 h106 h202
    have h204 : r0 14 ≠ 1 := exclude (Ne.symm (e0.2.1 13 14 rfl)) h203
    have h205 : r0 14 = 3 := only3 (r0 14) h107 h204 h15
    have h206 : r0 15 ≠ 3 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h205
    have h207 : r0 15 = 1 := only1 (r0 15) h16 h108 h206
    have h208 : r0 16 ≠ 1 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h207
    have h209 : r0 16 = 3 := only3 (r0 16) h109 h208 h17
    have h210 : r0 17 ≠ 3 := exclude (Ne.symm (e0.2.1 16 17 rfl)) h209
    have h211 : r0 17 = 2 := only2 (r0 17) h19 h18 h210
    have h212 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h211
    have h213 : r1 17 = 3 := only3 (r1 17) h70 h72 h212
    have h214 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h213
    have h215 : r2 17 = 0 := only0 (r2 17) h92 h91 h214
    exact ⟨h73,
      h75,
      h76,
      h77,
      h78,
      h79,
      h80,
      h81,
      h82,
      h83,
      h84,
      h85,
      h86,
      h87,
      h88,
      h89,
      h90,
      h215⟩
  -- comb18r0/DZ
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, last⟩ stop
    change r4 = dst at last
    subst dst
    have h0 : r0 0 ≠ 1 := e0.2.2.1 0 (by decide)
    have h1 : r0 0 ≠ 2 := exclude (Ne.symm (e0.1 0)) known.1
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h3 : r0 2 ≠ 2 := exclude (Ne.symm (e0.1 2)) known.2.2.1
    have h4 : r0 3 ≠ 0 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h5 : r0 4 ≠ 2 := exclude (Ne.symm (e0.1 4)) known.2.2.2.2.1
    have h6 : r0 5 ≠ 0 := exclude (Ne.symm (e0.1 5)) known.2.2.2.2.2.1
    have h7 : r0 6 ≠ 2 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h8 : r0 7 ≠ 0 := exclude (Ne.symm (e0.1 7)) known.2.2.2.2.2.2.2.1
    have h9 : r0 8 ≠ 2 := exclude (Ne.symm (e0.1 8)) known.2.2.2.2.2.2.2.2.1
    have h10 : r0 9 ≠ 0 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h11 : r0 10 ≠ 2 := exclude (Ne.symm (e0.1 10)) known.2.2.2.2.2.2.2.2.2.2.1
    have h12 : r0 11 ≠ 0 := exclude (Ne.symm (e0.1 11)) known.2.2.2.2.2.2.2.2.2.2.2.1
    have h13 : r0 12 ≠ 2 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14 : r0 13 ≠ 0 := exclude (Ne.symm (e0.1 13)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15 : r0 14 ≠ 2 := exclude (Ne.symm (e0.1 14)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 : r0 15 ≠ 0 := exclude (Ne.symm (e0.1 15)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17 : r0 16 ≠ 2 := exclude (Ne.symm (e0.1 16)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h18 : r0 17 ≠ 1 := e0.2.2.1 17 (by decide)
    have h19 : r0 17 ≠ 0 := exclude (Ne.symm (e0.1 17)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h20 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h30 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h33 : r1 4 = 0 := e1.2.2.2 4 0 rfl
    have h36 : r1 5 = 2 := e1.2.2.2 5 2 rfl
    have h39 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h42 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h45 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h48 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h51 : r1 10 = 0 := e1.2.2.2 10 0 rfl
    have h54 : r1 11 = 2 := e1.2.2.2 11 2 rfl
    have h57 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h60 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h63 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h66 : r1 15 = 2 := e1.2.2.2 15 2 rfl
    have h69 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h69
    have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r3 0 ≠ 2 := exclude (Ne.symm (e3.1 0)) h73
    have h76 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h77 : r3 1 ≠ 0 := exclude (Ne.symm (e3.1 1)) h76
    have h78 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h79 : r3 2 ≠ 2 := exclude (Ne.symm (e3.1 2)) h78
    have h80 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h81 : r3 3 ≠ 0 := exclude (Ne.symm (e3.1 3)) h80
    have h82 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h83 : r3 4 ≠ 2 := exclude (Ne.symm (e3.1 4)) h82
    have h84 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h85 : r3 5 ≠ 0 := exclude (Ne.symm (e3.1 5)) h84
    have h86 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h87 : r3 6 ≠ 2 := exclude (Ne.symm (e3.1 6)) h86
    have h88 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h89 : r3 7 ≠ 0 := exclude (Ne.symm (e3.1 7)) h88
    have h90 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h91 : r3 8 ≠ 2 := exclude (Ne.symm (e3.1 8)) h90
    have h92 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h93 : r3 9 ≠ 0 := exclude (Ne.symm (e3.1 9)) h92
    have h94 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h95 : r3 10 ≠ 2 := exclude (Ne.symm (e3.1 10)) h94
    have h96 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h97 : r3 11 ≠ 0 := exclude (Ne.symm (e3.1 11)) h96
    have h98 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h99 : r3 12 ≠ 2 := exclude (Ne.symm (e3.1 12)) h98
    have h100 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h101 : r3 13 ≠ 0 := exclude (Ne.symm (e3.1 13)) h100
    have h102 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h103 : r3 14 ≠ 2 := exclude (Ne.symm (e3.1 14)) h102
    have h104 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h105 : r3 15 ≠ 0 := exclude (Ne.symm (e3.1 15)) h104
    have h106 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h107 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h106
    have h108 : r3 16 ≠ 2 := exclude (Ne.symm (e3.1 16)) h106
    have h109 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h110 : r3 0 ≠ 1 := e3.2.2.1 0 (by decide)
    have h111 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
    have h112 : r4 0 = 0 := e4.2.2.2 0 0 rfl
    have h115 : r4 1 = 2 := e4.2.2.2 1 2 rfl
    have h118 : r4 2 = 0 := e4.2.2.2 2 0 rfl
    have h121 : r4 3 = 2 := e4.2.2.2 3 2 rfl
    have h124 : r4 4 = 0 := e4.2.2.2 4 0 rfl
    have h127 : r4 5 = 2 := e4.2.2.2 5 2 rfl
    have h130 : r4 6 = 0 := e4.2.2.2 6 0 rfl
    have h133 : r4 7 = 2 := e4.2.2.2 7 2 rfl
    have h136 : r4 8 = 0 := e4.2.2.2 8 0 rfl
    have h139 : r4 9 = 2 := e4.2.2.2 9 2 rfl
    have h142 : r4 10 = 0 := e4.2.2.2 10 0 rfl
    have h145 : r4 11 = 2 := e4.2.2.2 11 2 rfl
    have h148 : r4 12 = 0 := e4.2.2.2 12 0 rfl
    have h151 : r4 13 = 2 := e4.2.2.2 13 2 rfl
    have h154 : r4 14 = 0 := e4.2.2.2 14 0 rfl
    have h157 : r4 15 = 2 := e4.2.2.2 15 2 rfl
    have h160 : r4 16 = 0 := e4.2.2.2 16 0 rfl
    have h163 : r4 17 = 2 := e4.2.2.2 17 2 rfl
    have h165 : r0 0 ≠ 0 := exclude (e1.1 0) h20
    have h166 : r0 1 ≠ 2 := exclude (e1.1 1) h24
    have h167 : r0 2 ≠ 0 := exclude (e1.1 2) h27
    have h168 : r0 3 ≠ 2 := exclude (e1.1 3) h30
    have h169 : r0 4 ≠ 0 := exclude (e1.1 4) h33
    have h170 : r0 5 ≠ 2 := exclude (e1.1 5) h36
    have h171 : r0 6 ≠ 0 := exclude (e1.1 6) h39
    have h172 : r0 7 ≠ 2 := exclude (e1.1 7) h42
    have h173 : r0 8 ≠ 0 := exclude (e1.1 8) h45
    have h174 : r0 9 ≠ 2 := exclude (e1.1 9) h48
    have h175 : r0 10 ≠ 0 := exclude (e1.1 10) h51
    have h176 : r0 11 ≠ 2 := exclude (e1.1 11) h54
    have h177 : r0 12 ≠ 0 := exclude (e1.1 12) h57
    have h178 : r0 13 ≠ 2 := exclude (e1.1 13) h60
    have h179 : r0 14 ≠ 0 := exclude (e1.1 14) h63
    have h180 : r0 15 ≠ 2 := exclude (e1.1 15) h66
    have h181 : r0 16 ≠ 0 := exclude (e1.1 16) h69
    have h249 : r3 0 ≠ 0 := exclude (e4.1 0) h112
    have h250 : r3 1 ≠ 2 := exclude (e4.1 1) h115
    have h251 : r3 2 ≠ 0 := exclude (e4.1 2) h118
    have h252 : r3 3 ≠ 2 := exclude (e4.1 3) h121
    have h253 : r3 4 ≠ 0 := exclude (e4.1 4) h124
    have h254 : r3 5 ≠ 2 := exclude (e4.1 5) h127
    have h255 : r3 6 ≠ 0 := exclude (e4.1 6) h130
    have h256 : r3 7 ≠ 2 := exclude (e4.1 7) h133
    have h257 : r3 8 ≠ 0 := exclude (e4.1 8) h136
    have h258 : r3 9 ≠ 2 := exclude (e4.1 9) h139
    have h259 : r3 10 ≠ 0 := exclude (e4.1 10) h142
    have h260 : r3 11 ≠ 2 := exclude (e4.1 11) h145
    have h261 : r3 12 ≠ 0 := exclude (e4.1 12) h148
    have h262 : r3 13 ≠ 2 := exclude (e4.1 13) h151
    have h263 : r3 14 ≠ 0 := exclude (e4.1 14) h154
    have h264 : r3 15 ≠ 2 := exclude (e4.1 15) h157
    have h265 : r3 16 ≠ 0 := exclude (e4.1 16) h160
    have h266 : r3 17 ≠ 2 := exclude (e4.1 17) h163
    have h286 : r0 0 = 3 := only3 (r0 0) h165 h0 h1
    have h287 : r0 1 ≠ 3 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h286
    have h288 : r0 1 = 1 := only1 (r0 1) h2 h166 h287
    have h289 : r0 2 ≠ 1 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h288
    have h290 : r0 2 = 3 := only3 (r0 2) h167 h289 h3
    have h291 : r0 3 ≠ 3 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h290
    have h292 : r0 3 = 1 := only1 (r0 3) h4 h168 h291
    have h293 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h292
    have h294 : r0 4 = 3 := only3 (r0 4) h169 h293 h5
    have h295 : r0 5 ≠ 3 := exclude (Ne.symm (e0.2.1 4 5 rfl)) h294
    have h296 : r0 5 = 1 := only1 (r0 5) h6 h170 h295
    have h297 : r0 6 ≠ 1 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h296
    have h298 : r0 6 = 3 := only3 (r0 6) h171 h297 h7
    have h299 : r0 7 ≠ 3 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h298
    have h300 : r0 7 = 1 := only1 (r0 7) h8 h172 h299
    have h301 : r0 8 ≠ 1 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h300
    have h302 : r0 8 = 3 := only3 (r0 8) h173 h301 h9
    have h303 : r0 9 ≠ 3 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h302
    have h304 : r0 9 = 1 := only1 (r0 9) h10 h174 h303
    have h305 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h304
    have h306 : r0 10 = 3 := only3 (r0 10) h175 h305 h11
    have h307 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h306
    have h308 : r0 11 = 1 := only1 (r0 11) h12 h176 h307
    have h309 : r0 12 ≠ 1 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h308
    have h310 : r0 12 = 3 := only3 (r0 12) h177 h309 h13
    have h311 : r0 13 ≠ 3 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h310
    have h312 : r0 13 = 1 := only1 (r0 13) h14 h178 h311
    have h313 : r0 14 ≠ 1 := exclude (Ne.symm (e0.2.1 13 14 rfl)) h312
    have h314 : r0 14 = 3 := only3 (r0 14) h179 h313 h15
    have h315 : r0 15 ≠ 3 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h314
    have h316 : r0 15 = 1 := only1 (r0 15) h16 h180 h315
    have h317 : r0 16 ≠ 1 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h316
    have h318 : r0 16 = 3 := only3 (r0 16) h181 h317 h17
    have h319 : r0 17 ≠ 3 := exclude (Ne.symm (e0.2.1 16 17 rfl)) h318
    have h320 : r0 17 = 2 := only2 (r0 17) h19 h18 h319
    have h321 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h320
    have h322 : r1 17 = 3 := only3 (r1 17) h70 h72 h321
    have h323 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h322
    have h324 : r2 17 = 0 := only0 (r2 17) h109 h107 h323
    have h325 : r3 17 ≠ 0 := exclude (Ne.symm (e3.1 17)) h324
    have h326 : r3 0 = 3 := only3 (r3 0) h249 h110 h75
    have h327 : r3 1 ≠ 3 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h326
    have h328 : r3 1 = 1 := only1 (r3 1) h77 h250 h327
    have h329 : r3 2 ≠ 1 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h328
    have h330 : r3 2 = 3 := only3 (r3 2) h251 h329 h79
    have h331 : r3 3 ≠ 3 := exclude (Ne.symm (e3.2.1 2 3 rfl)) h330
    have h332 : r3 3 = 1 := only1 (r3 3) h81 h252 h331
    have h333 : r3 4 ≠ 1 := exclude (Ne.symm (e3.2.1 3 4 rfl)) h332
    have h334 : r3 4 = 3 := only3 (r3 4) h253 h333 h83
    have h335 : r3 5 ≠ 3 := exclude (Ne.symm (e3.2.1 4 5 rfl)) h334
    have h336 : r3 5 = 1 := only1 (r3 5) h85 h254 h335
    have h337 : r3 6 ≠ 1 := exclude (Ne.symm (e3.2.1 5 6 rfl)) h336
    have h338 : r3 6 = 3 := only3 (r3 6) h255 h337 h87
    have h339 : r3 7 ≠ 3 := exclude (Ne.symm (e3.2.1 6 7 rfl)) h338
    have h340 : r3 7 = 1 := only1 (r3 7) h89 h256 h339
    have h341 : r3 8 ≠ 1 := exclude (Ne.symm (e3.2.1 7 8 rfl)) h340
    have h342 : r3 8 = 3 := only3 (r3 8) h257 h341 h91
    have h343 : r3 9 ≠ 3 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h342
    have h344 : r3 9 = 1 := only1 (r3 9) h93 h258 h343
    have h345 : r3 10 ≠ 1 := exclude (Ne.symm (e3.2.1 9 10 rfl)) h344
    have h346 : r3 10 = 3 := only3 (r3 10) h259 h345 h95
    have h347 : r3 11 ≠ 3 := exclude (Ne.symm (e3.2.1 10 11 rfl)) h346
    have h348 : r3 11 = 1 := only1 (r3 11) h97 h260 h347
    have h349 : r3 12 ≠ 1 := exclude (Ne.symm (e3.2.1 11 12 rfl)) h348
    have h350 : r3 12 = 3 := only3 (r3 12) h261 h349 h99
    have h351 : r3 13 ≠ 3 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h350
    have h352 : r3 13 = 1 := only1 (r3 13) h101 h262 h351
    have h353 : r3 14 ≠ 1 := exclude (Ne.symm (e3.2.1 13 14 rfl)) h352
    have h354 : r3 14 = 3 := only3 (r3 14) h263 h353 h103
    have h355 : r3 15 ≠ 3 := exclude (Ne.symm (e3.2.1 14 15 rfl)) h354
    have h356 : r3 15 = 1 := only1 (r3 15) h105 h264 h355
    have h357 : r3 16 ≠ 1 := exclude (Ne.symm (e3.2.1 15 16 rfl)) h356
    have h358 : r3 16 = 3 := only3 (r3 16) h265 h357 h108
    have h359 : r3 17 ≠ 3 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h358
    exact empty (r3 17) h325 h111 h266 h359

end comb18r0

namespace comb18r1

def mask (w : Full 18) : Prop :=
  w 0 = 2 ∧
  w 1 = 0 ∧
  w 2 = 2 ∧
  w 3 = 0 ∧
  w 4 = 2 ∧
  w 5 = 0 ∧
  w 6 = 2 ∧
  w 7 = 0 ∧
  w 8 = 2 ∧
  w 9 = 0 ∧
  w 10 = 2 ∧
  w 11 = 0 ∧
  w 12 = 2 ∧
  w 13 = 0 ∧
  w 14 = 2 ∧
  w 15 = 0 ∧
  w 16 = 2 ∧
  w 17 = 0

theorem cut : Strip.Return.Cut (Grid.rect 18 2)
    Blocks.comb18r1.a Blocks.comb18r1.d Blocks.comb18r1.z := by
  refine Strip.Return.Cut.forward mask ?_ ?_ ?_
  -- comb18r1/A
  · rintro dst ⟨src, init, r0, e0, last⟩
    change r0 = dst at last
    subst dst
    have h0 : r0 0 = 2 := e0.2.2.2 0 2 rfl
    have h3 : r0 1 = 0 := e0.2.2.2 1 0 rfl
    have h6 : r0 2 = 2 := e0.2.2.2 2 2 rfl
    have h9 : r0 3 = 0 := e0.2.2.2 3 0 rfl
    have h12 : r0 4 = 2 := e0.2.2.2 4 2 rfl
    have h15 : r0 5 = 0 := e0.2.2.2 5 0 rfl
    have h18 : r0 6 = 2 := e0.2.2.2 6 2 rfl
    have h21 : r0 7 = 0 := e0.2.2.2 7 0 rfl
    have h24 : r0 8 = 2 := e0.2.2.2 8 2 rfl
    have h27 : r0 9 = 0 := e0.2.2.2 9 0 rfl
    have h30 : r0 10 = 2 := e0.2.2.2 10 2 rfl
    have h33 : r0 11 = 0 := e0.2.2.2 11 0 rfl
    have h36 : r0 12 = 2 := e0.2.2.2 12 2 rfl
    have h39 : r0 13 = 0 := e0.2.2.2 13 0 rfl
    have h42 : r0 14 = 2 := e0.2.2.2 14 2 rfl
    have h45 : r0 15 = 0 := e0.2.2.2 15 0 rfl
    have h48 : r0 16 = 2 := e0.2.2.2 16 2 rfl
    have h51 : r0 17 = 0 := e0.2.2.2 17 0 rfl
    exact ⟨h0,
      h3,
      h6,
      h9,
      h12,
      h15,
      h18,
      h21,
      h24,
      h27,
      h30,
      h33,
      h36,
      h39,
      h42,
      h45,
      h48,
      h51⟩
  -- comb18r1/D
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, last⟩
    change r2 = dst at last
    subst dst
    have h0 : r0 0 ≠ 1 := e0.2.2.1 0 (by decide)
    have h1 : r0 0 ≠ 2 := exclude (Ne.symm (e0.1 0)) known.1
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h3 : r0 2 ≠ 2 := exclude (Ne.symm (e0.1 2)) known.2.2.1
    have h4 : r0 3 ≠ 0 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h5 : r0 4 ≠ 2 := exclude (Ne.symm (e0.1 4)) known.2.2.2.2.1
    have h6 : r0 5 ≠ 0 := exclude (Ne.symm (e0.1 5)) known.2.2.2.2.2.1
    have h7 : r0 6 ≠ 2 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h8 : r0 7 ≠ 0 := exclude (Ne.symm (e0.1 7)) known.2.2.2.2.2.2.2.1
    have h9 : r0 8 ≠ 2 := exclude (Ne.symm (e0.1 8)) known.2.2.2.2.2.2.2.2.1
    have h10 : r0 9 ≠ 0 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h11 : r0 10 ≠ 2 := exclude (Ne.symm (e0.1 10)) known.2.2.2.2.2.2.2.2.2.2.1
    have h12 : r0 11 ≠ 0 := exclude (Ne.symm (e0.1 11)) known.2.2.2.2.2.2.2.2.2.2.2.1
    have h13 : r0 12 ≠ 2 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14 : r0 13 ≠ 0 := exclude (Ne.symm (e0.1 13)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15 : r0 14 ≠ 2 := exclude (Ne.symm (e0.1 14)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 : r0 15 ≠ 0 := exclude (Ne.symm (e0.1 15)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17 : r0 16 ≠ 2 := exclude (Ne.symm (e0.1 16)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h18 : r0 17 ≠ 1 := e0.2.2.1 17 (by decide)
    have h19 : r0 17 ≠ 0 := exclude (Ne.symm (e0.1 17)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h20 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h30 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h33 : r1 4 = 0 := e1.2.2.2 4 0 rfl
    have h36 : r1 5 = 2 := e1.2.2.2 5 2 rfl
    have h39 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h42 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h45 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h48 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h51 : r1 10 = 0 := e1.2.2.2 10 0 rfl
    have h54 : r1 11 = 2 := e1.2.2.2 11 2 rfl
    have h57 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h60 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h63 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h66 : r1 15 = 2 := e1.2.2.2 15 2 rfl
    have h69 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h69
    have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h76 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h77 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h78 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h79 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h80 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h81 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h82 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h83 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h84 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h85 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h86 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h87 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h88 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h89 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h90 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h91 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h90
    have h92 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h93 : r0 0 ≠ 0 := exclude (e1.1 0) h20
    have h94 : r0 1 ≠ 2 := exclude (e1.1 1) h24
    have h95 : r0 2 ≠ 0 := exclude (e1.1 2) h27
    have h96 : r0 3 ≠ 2 := exclude (e1.1 3) h30
    have h97 : r0 4 ≠ 0 := exclude (e1.1 4) h33
    have h98 : r0 5 ≠ 2 := exclude (e1.1 5) h36
    have h99 : r0 6 ≠ 0 := exclude (e1.1 6) h39
    have h100 : r0 7 ≠ 2 := exclude (e1.1 7) h42
    have h101 : r0 8 ≠ 0 := exclude (e1.1 8) h45
    have h102 : r0 9 ≠ 2 := exclude (e1.1 9) h48
    have h103 : r0 10 ≠ 0 := exclude (e1.1 10) h51
    have h104 : r0 11 ≠ 2 := exclude (e1.1 11) h54
    have h105 : r0 12 ≠ 0 := exclude (e1.1 12) h57
    have h106 : r0 13 ≠ 2 := exclude (e1.1 13) h60
    have h107 : r0 14 ≠ 0 := exclude (e1.1 14) h63
    have h108 : r0 15 ≠ 2 := exclude (e1.1 15) h66
    have h109 : r0 16 ≠ 0 := exclude (e1.1 16) h69
    have h177 : r0 0 = 3 := only3 (r0 0) h93 h0 h1
    have h178 : r0 1 ≠ 3 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h177
    have h179 : r0 1 = 1 := only1 (r0 1) h2 h94 h178
    have h180 : r0 2 ≠ 1 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h179
    have h181 : r0 2 = 3 := only3 (r0 2) h95 h180 h3
    have h182 : r0 3 ≠ 3 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h181
    have h183 : r0 3 = 1 := only1 (r0 3) h4 h96 h182
    have h184 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h183
    have h185 : r0 4 = 3 := only3 (r0 4) h97 h184 h5
    have h186 : r0 5 ≠ 3 := exclude (Ne.symm (e0.2.1 4 5 rfl)) h185
    have h187 : r0 5 = 1 := only1 (r0 5) h6 h98 h186
    have h188 : r0 6 ≠ 1 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h187
    have h189 : r0 6 = 3 := only3 (r0 6) h99 h188 h7
    have h190 : r0 7 ≠ 3 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h189
    have h191 : r0 7 = 1 := only1 (r0 7) h8 h100 h190
    have h192 : r0 8 ≠ 1 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h191
    have h193 : r0 8 = 3 := only3 (r0 8) h101 h192 h9
    have h194 : r0 9 ≠ 3 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h193
    have h195 : r0 9 = 1 := only1 (r0 9) h10 h102 h194
    have h196 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h195
    have h197 : r0 10 = 3 := only3 (r0 10) h103 h196 h11
    have h198 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h197
    have h199 : r0 11 = 1 := only1 (r0 11) h12 h104 h198
    have h200 : r0 12 ≠ 1 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h199
    have h201 : r0 12 = 3 := only3 (r0 12) h105 h200 h13
    have h202 : r0 13 ≠ 3 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h201
    have h203 : r0 13 = 1 := only1 (r0 13) h14 h106 h202
    have h204 : r0 14 ≠ 1 := exclude (Ne.symm (e0.2.1 13 14 rfl)) h203
    have h205 : r0 14 = 3 := only3 (r0 14) h107 h204 h15
    have h206 : r0 15 ≠ 3 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h205
    have h207 : r0 15 = 1 := only1 (r0 15) h16 h108 h206
    have h208 : r0 16 ≠ 1 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h207
    have h209 : r0 16 = 3 := only3 (r0 16) h109 h208 h17
    have h210 : r0 17 ≠ 3 := exclude (Ne.symm (e0.2.1 16 17 rfl)) h209
    have h211 : r0 17 = 2 := only2 (r0 17) h19 h18 h210
    have h212 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h211
    have h213 : r1 17 = 3 := only3 (r1 17) h70 h72 h212
    have h214 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h213
    have h215 : r2 17 = 0 := only0 (r2 17) h92 h91 h214
    exact ⟨h73,
      h75,
      h76,
      h77,
      h78,
      h79,
      h80,
      h81,
      h82,
      h83,
      h84,
      h85,
      h86,
      h87,
      h88,
      h89,
      h90,
      h215⟩
  -- comb18r1/DZ
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, last⟩ stop
    change r5 = dst at last
    subst dst
    have h0 : r0 0 ≠ 1 := e0.2.2.1 0 (by decide)
    have h1 : r0 0 ≠ 2 := exclude (Ne.symm (e0.1 0)) known.1
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h3 : r0 2 ≠ 2 := exclude (Ne.symm (e0.1 2)) known.2.2.1
    have h4 : r0 3 ≠ 0 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h5 : r0 4 ≠ 2 := exclude (Ne.symm (e0.1 4)) known.2.2.2.2.1
    have h6 : r0 5 ≠ 0 := exclude (Ne.symm (e0.1 5)) known.2.2.2.2.2.1
    have h7 : r0 6 ≠ 2 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h8 : r0 7 ≠ 0 := exclude (Ne.symm (e0.1 7)) known.2.2.2.2.2.2.2.1
    have h9 : r0 8 ≠ 2 := exclude (Ne.symm (e0.1 8)) known.2.2.2.2.2.2.2.2.1
    have h10 : r0 9 ≠ 0 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h11 : r0 10 ≠ 2 := exclude (Ne.symm (e0.1 10)) known.2.2.2.2.2.2.2.2.2.2.1
    have h12 : r0 11 ≠ 0 := exclude (Ne.symm (e0.1 11)) known.2.2.2.2.2.2.2.2.2.2.2.1
    have h13 : r0 12 ≠ 2 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14 : r0 13 ≠ 0 := exclude (Ne.symm (e0.1 13)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15 : r0 14 ≠ 2 := exclude (Ne.symm (e0.1 14)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 : r0 15 ≠ 0 := exclude (Ne.symm (e0.1 15)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17 : r0 16 ≠ 2 := exclude (Ne.symm (e0.1 16)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h18 : r0 17 ≠ 1 := e0.2.2.1 17 (by decide)
    have h19 : r0 17 ≠ 0 := exclude (Ne.symm (e0.1 17)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h20 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h30 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h33 : r1 4 = 0 := e1.2.2.2 4 0 rfl
    have h36 : r1 5 = 2 := e1.2.2.2 5 2 rfl
    have h39 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h42 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h45 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h48 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h51 : r1 10 = 0 := e1.2.2.2 10 0 rfl
    have h54 : r1 11 = 2 := e1.2.2.2 11 2 rfl
    have h57 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h60 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h63 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h66 : r1 15 = 2 := e1.2.2.2 15 2 rfl
    have h69 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h69
    have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r3 0 ≠ 2 := exclude (Ne.symm (e3.1 0)) h73
    have h76 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h77 : r3 1 ≠ 0 := exclude (Ne.symm (e3.1 1)) h76
    have h78 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h79 : r3 2 ≠ 2 := exclude (Ne.symm (e3.1 2)) h78
    have h80 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h81 : r3 3 ≠ 0 := exclude (Ne.symm (e3.1 3)) h80
    have h82 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h83 : r3 4 ≠ 2 := exclude (Ne.symm (e3.1 4)) h82
    have h84 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h85 : r3 5 ≠ 0 := exclude (Ne.symm (e3.1 5)) h84
    have h86 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h87 : r3 6 ≠ 2 := exclude (Ne.symm (e3.1 6)) h86
    have h88 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h89 : r3 7 ≠ 0 := exclude (Ne.symm (e3.1 7)) h88
    have h90 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h91 : r3 8 ≠ 2 := exclude (Ne.symm (e3.1 8)) h90
    have h92 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h93 : r3 9 ≠ 0 := exclude (Ne.symm (e3.1 9)) h92
    have h94 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h95 : r3 10 ≠ 2 := exclude (Ne.symm (e3.1 10)) h94
    have h96 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h97 : r3 11 ≠ 0 := exclude (Ne.symm (e3.1 11)) h96
    have h98 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h99 : r3 12 ≠ 2 := exclude (Ne.symm (e3.1 12)) h98
    have h100 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h101 : r3 13 ≠ 0 := exclude (Ne.symm (e3.1 13)) h100
    have h102 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h103 : r3 14 ≠ 2 := exclude (Ne.symm (e3.1 14)) h102
    have h104 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h105 : r3 15 ≠ 0 := exclude (Ne.symm (e3.1 15)) h104
    have h106 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h107 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h106
    have h108 : r3 16 ≠ 2 := exclude (Ne.symm (e3.1 16)) h106
    have h109 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h110 : r3 0 ≠ 1 := e3.2.2.1 0 (by decide)
    have h111 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
    have h112 : r4 0 = 0 := e4.2.2.2 0 0 rfl
    have h116 : r4 1 = 2 := e4.2.2.2 1 2 rfl
    have h119 : r4 2 = 0 := e4.2.2.2 2 0 rfl
    have h122 : r4 3 = 2 := e4.2.2.2 3 2 rfl
    have h125 : r4 4 = 0 := e4.2.2.2 4 0 rfl
    have h128 : r4 5 = 2 := e4.2.2.2 5 2 rfl
    have h131 : r4 6 = 0 := e4.2.2.2 6 0 rfl
    have h134 : r4 7 = 2 := e4.2.2.2 7 2 rfl
    have h137 : r4 8 = 0 := e4.2.2.2 8 0 rfl
    have h140 : r4 9 = 2 := e4.2.2.2 9 2 rfl
    have h143 : r4 10 = 0 := e4.2.2.2 10 0 rfl
    have h146 : r4 11 = 2 := e4.2.2.2 11 2 rfl
    have h149 : r4 12 = 0 := e4.2.2.2 12 0 rfl
    have h152 : r4 13 = 2 := e4.2.2.2 13 2 rfl
    have h155 : r4 14 = 0 := e4.2.2.2 14 0 rfl
    have h158 : r4 15 = 2 := e4.2.2.2 15 2 rfl
    have h161 : r4 16 = 0 := e4.2.2.2 16 0 rfl
    have h164 : r4 17 = 2 := e4.2.2.2 17 2 rfl
    have h185 : r0 0 ≠ 0 := exclude (e1.1 0) h20
    have h186 : r0 1 ≠ 2 := exclude (e1.1 1) h24
    have h187 : r0 2 ≠ 0 := exclude (e1.1 2) h27
    have h188 : r0 3 ≠ 2 := exclude (e1.1 3) h30
    have h189 : r0 4 ≠ 0 := exclude (e1.1 4) h33
    have h190 : r0 5 ≠ 2 := exclude (e1.1 5) h36
    have h191 : r0 6 ≠ 0 := exclude (e1.1 6) h39
    have h192 : r0 7 ≠ 2 := exclude (e1.1 7) h42
    have h193 : r0 8 ≠ 0 := exclude (e1.1 8) h45
    have h194 : r0 9 ≠ 2 := exclude (e1.1 9) h48
    have h195 : r0 10 ≠ 0 := exclude (e1.1 10) h51
    have h196 : r0 11 ≠ 2 := exclude (e1.1 11) h54
    have h197 : r0 12 ≠ 0 := exclude (e1.1 12) h57
    have h198 : r0 13 ≠ 2 := exclude (e1.1 13) h60
    have h199 : r0 14 ≠ 0 := exclude (e1.1 14) h63
    have h200 : r0 15 ≠ 2 := exclude (e1.1 15) h66
    have h201 : r0 16 ≠ 0 := exclude (e1.1 16) h69
    have h269 : r3 0 ≠ 0 := exclude (e4.1 0) h112
    have h270 : r3 1 ≠ 2 := exclude (e4.1 1) h116
    have h271 : r3 2 ≠ 0 := exclude (e4.1 2) h119
    have h272 : r3 3 ≠ 2 := exclude (e4.1 3) h122
    have h273 : r3 4 ≠ 0 := exclude (e4.1 4) h125
    have h274 : r3 5 ≠ 2 := exclude (e4.1 5) h128
    have h275 : r3 6 ≠ 0 := exclude (e4.1 6) h131
    have h276 : r3 7 ≠ 2 := exclude (e4.1 7) h134
    have h277 : r3 8 ≠ 0 := exclude (e4.1 8) h137
    have h278 : r3 9 ≠ 2 := exclude (e4.1 9) h140
    have h279 : r3 10 ≠ 0 := exclude (e4.1 10) h143
    have h280 : r3 11 ≠ 2 := exclude (e4.1 11) h146
    have h281 : r3 12 ≠ 0 := exclude (e4.1 12) h149
    have h282 : r3 13 ≠ 2 := exclude (e4.1 13) h152
    have h283 : r3 14 ≠ 0 := exclude (e4.1 14) h155
    have h284 : r3 15 ≠ 2 := exclude (e4.1 15) h158
    have h285 : r3 16 ≠ 0 := exclude (e4.1 16) h161
    have h286 : r3 17 ≠ 2 := exclude (e4.1 17) h164
    have h322 : r0 0 = 3 := only3 (r0 0) h185 h0 h1
    have h323 : r0 1 ≠ 3 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h322
    have h324 : r0 1 = 1 := only1 (r0 1) h2 h186 h323
    have h325 : r0 2 ≠ 1 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h324
    have h326 : r0 2 = 3 := only3 (r0 2) h187 h325 h3
    have h327 : r0 3 ≠ 3 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h326
    have h328 : r0 3 = 1 := only1 (r0 3) h4 h188 h327
    have h329 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h328
    have h330 : r0 4 = 3 := only3 (r0 4) h189 h329 h5
    have h331 : r0 5 ≠ 3 := exclude (Ne.symm (e0.2.1 4 5 rfl)) h330
    have h332 : r0 5 = 1 := only1 (r0 5) h6 h190 h331
    have h333 : r0 6 ≠ 1 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h332
    have h334 : r0 6 = 3 := only3 (r0 6) h191 h333 h7
    have h335 : r0 7 ≠ 3 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h334
    have h336 : r0 7 = 1 := only1 (r0 7) h8 h192 h335
    have h337 : r0 8 ≠ 1 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h336
    have h338 : r0 8 = 3 := only3 (r0 8) h193 h337 h9
    have h339 : r0 9 ≠ 3 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h338
    have h340 : r0 9 = 1 := only1 (r0 9) h10 h194 h339
    have h341 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h340
    have h342 : r0 10 = 3 := only3 (r0 10) h195 h341 h11
    have h343 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h342
    have h344 : r0 11 = 1 := only1 (r0 11) h12 h196 h343
    have h345 : r0 12 ≠ 1 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h344
    have h346 : r0 12 = 3 := only3 (r0 12) h197 h345 h13
    have h347 : r0 13 ≠ 3 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h346
    have h348 : r0 13 = 1 := only1 (r0 13) h14 h198 h347
    have h349 : r0 14 ≠ 1 := exclude (Ne.symm (e0.2.1 13 14 rfl)) h348
    have h350 : r0 14 = 3 := only3 (r0 14) h199 h349 h15
    have h351 : r0 15 ≠ 3 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h350
    have h352 : r0 15 = 1 := only1 (r0 15) h16 h200 h351
    have h353 : r0 16 ≠ 1 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h352
    have h354 : r0 16 = 3 := only3 (r0 16) h201 h353 h17
    have h355 : r0 17 ≠ 3 := exclude (Ne.symm (e0.2.1 16 17 rfl)) h354
    have h356 : r0 17 = 2 := only2 (r0 17) h19 h18 h355
    have h357 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h356
    have h358 : r1 17 = 3 := only3 (r1 17) h70 h72 h357
    have h359 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h358
    have h360 : r2 17 = 0 := only0 (r2 17) h109 h107 h359
    have h361 : r3 17 ≠ 0 := exclude (Ne.symm (e3.1 17)) h360
    have h362 : r3 0 = 3 := only3 (r3 0) h269 h110 h75
    have h363 : r3 1 ≠ 3 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h362
    have h364 : r3 1 = 1 := only1 (r3 1) h77 h270 h363
    have h365 : r3 2 ≠ 1 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h364
    have h366 : r3 2 = 3 := only3 (r3 2) h271 h365 h79
    have h367 : r3 3 ≠ 3 := exclude (Ne.symm (e3.2.1 2 3 rfl)) h366
    have h368 : r3 3 = 1 := only1 (r3 3) h81 h272 h367
    have h369 : r3 4 ≠ 1 := exclude (Ne.symm (e3.2.1 3 4 rfl)) h368
    have h370 : r3 4 = 3 := only3 (r3 4) h273 h369 h83
    have h371 : r3 5 ≠ 3 := exclude (Ne.symm (e3.2.1 4 5 rfl)) h370
    have h372 : r3 5 = 1 := only1 (r3 5) h85 h274 h371
    have h373 : r3 6 ≠ 1 := exclude (Ne.symm (e3.2.1 5 6 rfl)) h372
    have h374 : r3 6 = 3 := only3 (r3 6) h275 h373 h87
    have h375 : r3 7 ≠ 3 := exclude (Ne.symm (e3.2.1 6 7 rfl)) h374
    have h376 : r3 7 = 1 := only1 (r3 7) h89 h276 h375
    have h377 : r3 8 ≠ 1 := exclude (Ne.symm (e3.2.1 7 8 rfl)) h376
    have h378 : r3 8 = 3 := only3 (r3 8) h277 h377 h91
    have h379 : r3 9 ≠ 3 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h378
    have h380 : r3 9 = 1 := only1 (r3 9) h93 h278 h379
    have h381 : r3 10 ≠ 1 := exclude (Ne.symm (e3.2.1 9 10 rfl)) h380
    have h382 : r3 10 = 3 := only3 (r3 10) h279 h381 h95
    have h383 : r3 11 ≠ 3 := exclude (Ne.symm (e3.2.1 10 11 rfl)) h382
    have h384 : r3 11 = 1 := only1 (r3 11) h97 h280 h383
    have h385 : r3 12 ≠ 1 := exclude (Ne.symm (e3.2.1 11 12 rfl)) h384
    have h386 : r3 12 = 3 := only3 (r3 12) h281 h385 h99
    have h387 : r3 13 ≠ 3 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h386
    have h388 : r3 13 = 1 := only1 (r3 13) h101 h282 h387
    have h389 : r3 14 ≠ 1 := exclude (Ne.symm (e3.2.1 13 14 rfl)) h388
    have h390 : r3 14 = 3 := only3 (r3 14) h283 h389 h103
    have h391 : r3 15 ≠ 3 := exclude (Ne.symm (e3.2.1 14 15 rfl)) h390
    have h392 : r3 15 = 1 := only1 (r3 15) h105 h284 h391
    have h393 : r3 16 ≠ 1 := exclude (Ne.symm (e3.2.1 15 16 rfl)) h392
    have h394 : r3 16 = 3 := only3 (r3 16) h285 h393 h108
    have h395 : r3 17 ≠ 3 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h394
    exact empty (r3 17) h361 h111 h286 h395

end comb18r1

namespace comb18r2

def mask (w : Full 18) : Prop :=
  w 0 = 2 ∧
  w 1 = 0 ∧
  w 2 = 2 ∧
  w 3 = 0 ∧
  w 4 = 2 ∧
  w 5 = 0 ∧
  w 6 = 2 ∧
  w 7 = 0 ∧
  w 8 = 2 ∧
  w 9 = 0 ∧
  w 10 = 2 ∧
  w 11 = 0 ∧
  w 12 = 2 ∧
  w 13 = 0 ∧
  w 14 = 2 ∧
  w 15 = 0 ∧
  w 16 = 2 ∧
  w 17 = 0

theorem cut : Strip.Return.Cut (Grid.rect 18 2)
    Blocks.comb18r2.a Blocks.comb18r2.d Blocks.comb18r2.z := by
  refine Strip.Return.Cut.forward mask ?_ ?_ ?_
  -- comb18r2/A
  · rintro dst ⟨src, init, r0, e0, r1, e1, r2, e2, last⟩
    change r2 = dst at last
    subst dst
    have h0 : r0 0 = 0 := e0.2.2.2 0 0 rfl
    have h3 : r1 0 ≠ 0 := exclude (Ne.symm (e1.1 0)) h0
    have h20 : r0 17 = 2 := e0.2.2.2 17 2 rfl
    have h22 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h20
    have h23 : r1 0 ≠ 1 := e1.2.2.1 0 (by decide)
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h28 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h27
    have h30 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h31 : r2 0 ≠ 1 := e2.2.2.1 0 (by decide)
    have h32 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h34 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h36 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h38 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h40 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h42 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h44 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h46 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h48 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h50 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h52 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h54 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h56 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h58 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h60 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h61 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h62 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h61
    have h63 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h71 : r1 0 ≠ 2 := exclude (e1.2.1 0 1 rfl) h24
    have h91 : r1 17 = 3 := only3 (r1 17) h28 h30 h22
    have h92 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h91
    have h93 : r2 0 ≠ 0 := exclude (e2.2.1 0 1 rfl) h32
    have h126 : r2 17 = 0 := only0 (r2 17) h63 h62 h92
    have h130 : r1 0 = 3 := only3 (r1 0) h3 h23 h71
    have h131 : r2 0 ≠ 3 := exclude (Ne.symm (e2.1 0)) h130
    have h132 : r2 0 = 2 := only2 (r2 0) h93 h31 h131
    exact ⟨h132,
      h32,
      h34,
      h36,
      h38,
      h40,
      h42,
      h44,
      h46,
      h48,
      h50,
      h52,
      h54,
      h56,
      h58,
      h60,
      h61,
      h126⟩
  -- comb18r2/D
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, last⟩
    change r2 = dst at last
    subst dst
    have h0 : r0 0 ≠ 1 := e0.2.2.1 0 (by decide)
    have h1 : r0 0 ≠ 2 := exclude (Ne.symm (e0.1 0)) known.1
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h3 : r0 2 ≠ 2 := exclude (Ne.symm (e0.1 2)) known.2.2.1
    have h4 : r0 3 ≠ 0 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h5 : r0 4 ≠ 2 := exclude (Ne.symm (e0.1 4)) known.2.2.2.2.1
    have h6 : r0 5 ≠ 0 := exclude (Ne.symm (e0.1 5)) known.2.2.2.2.2.1
    have h7 : r0 6 ≠ 2 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h8 : r0 7 ≠ 0 := exclude (Ne.symm (e0.1 7)) known.2.2.2.2.2.2.2.1
    have h9 : r0 8 ≠ 2 := exclude (Ne.symm (e0.1 8)) known.2.2.2.2.2.2.2.2.1
    have h10 : r0 9 ≠ 0 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h11 : r0 10 ≠ 2 := exclude (Ne.symm (e0.1 10)) known.2.2.2.2.2.2.2.2.2.2.1
    have h12 : r0 11 ≠ 0 := exclude (Ne.symm (e0.1 11)) known.2.2.2.2.2.2.2.2.2.2.2.1
    have h13 : r0 12 ≠ 2 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14 : r0 13 ≠ 0 := exclude (Ne.symm (e0.1 13)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15 : r0 14 ≠ 2 := exclude (Ne.symm (e0.1 14)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 : r0 15 ≠ 0 := exclude (Ne.symm (e0.1 15)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17 : r0 16 ≠ 2 := exclude (Ne.symm (e0.1 16)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h18 : r0 17 ≠ 1 := e0.2.2.1 17 (by decide)
    have h19 : r0 17 ≠ 0 := exclude (Ne.symm (e0.1 17)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h20 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h30 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h33 : r1 4 = 0 := e1.2.2.2 4 0 rfl
    have h36 : r1 5 = 2 := e1.2.2.2 5 2 rfl
    have h39 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h42 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h45 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h48 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h51 : r1 10 = 0 := e1.2.2.2 10 0 rfl
    have h54 : r1 11 = 2 := e1.2.2.2 11 2 rfl
    have h57 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h60 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h63 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h66 : r1 15 = 2 := e1.2.2.2 15 2 rfl
    have h69 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h69
    have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h76 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h77 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h78 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h79 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h80 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h81 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h82 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h83 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h84 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h85 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h86 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h87 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h88 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h89 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h90 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h91 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h90
    have h92 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h93 : r0 0 ≠ 0 := exclude (e1.1 0) h20
    have h94 : r0 1 ≠ 2 := exclude (e1.1 1) h24
    have h95 : r0 2 ≠ 0 := exclude (e1.1 2) h27
    have h96 : r0 3 ≠ 2 := exclude (e1.1 3) h30
    have h97 : r0 4 ≠ 0 := exclude (e1.1 4) h33
    have h98 : r0 5 ≠ 2 := exclude (e1.1 5) h36
    have h99 : r0 6 ≠ 0 := exclude (e1.1 6) h39
    have h100 : r0 7 ≠ 2 := exclude (e1.1 7) h42
    have h101 : r0 8 ≠ 0 := exclude (e1.1 8) h45
    have h102 : r0 9 ≠ 2 := exclude (e1.1 9) h48
    have h103 : r0 10 ≠ 0 := exclude (e1.1 10) h51
    have h104 : r0 11 ≠ 2 := exclude (e1.1 11) h54
    have h105 : r0 12 ≠ 0 := exclude (e1.1 12) h57
    have h106 : r0 13 ≠ 2 := exclude (e1.1 13) h60
    have h107 : r0 14 ≠ 0 := exclude (e1.1 14) h63
    have h108 : r0 15 ≠ 2 := exclude (e1.1 15) h66
    have h109 : r0 16 ≠ 0 := exclude (e1.1 16) h69
    have h177 : r0 0 = 3 := only3 (r0 0) h93 h0 h1
    have h178 : r0 1 ≠ 3 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h177
    have h179 : r0 1 = 1 := only1 (r0 1) h2 h94 h178
    have h180 : r0 2 ≠ 1 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h179
    have h181 : r0 2 = 3 := only3 (r0 2) h95 h180 h3
    have h182 : r0 3 ≠ 3 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h181
    have h183 : r0 3 = 1 := only1 (r0 3) h4 h96 h182
    have h184 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h183
    have h185 : r0 4 = 3 := only3 (r0 4) h97 h184 h5
    have h186 : r0 5 ≠ 3 := exclude (Ne.symm (e0.2.1 4 5 rfl)) h185
    have h187 : r0 5 = 1 := only1 (r0 5) h6 h98 h186
    have h188 : r0 6 ≠ 1 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h187
    have h189 : r0 6 = 3 := only3 (r0 6) h99 h188 h7
    have h190 : r0 7 ≠ 3 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h189
    have h191 : r0 7 = 1 := only1 (r0 7) h8 h100 h190
    have h192 : r0 8 ≠ 1 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h191
    have h193 : r0 8 = 3 := only3 (r0 8) h101 h192 h9
    have h194 : r0 9 ≠ 3 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h193
    have h195 : r0 9 = 1 := only1 (r0 9) h10 h102 h194
    have h196 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h195
    have h197 : r0 10 = 3 := only3 (r0 10) h103 h196 h11
    have h198 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h197
    have h199 : r0 11 = 1 := only1 (r0 11) h12 h104 h198
    have h200 : r0 12 ≠ 1 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h199
    have h201 : r0 12 = 3 := only3 (r0 12) h105 h200 h13
    have h202 : r0 13 ≠ 3 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h201
    have h203 : r0 13 = 1 := only1 (r0 13) h14 h106 h202
    have h204 : r0 14 ≠ 1 := exclude (Ne.symm (e0.2.1 13 14 rfl)) h203
    have h205 : r0 14 = 3 := only3 (r0 14) h107 h204 h15
    have h206 : r0 15 ≠ 3 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h205
    have h207 : r0 15 = 1 := only1 (r0 15) h16 h108 h206
    have h208 : r0 16 ≠ 1 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h207
    have h209 : r0 16 = 3 := only3 (r0 16) h109 h208 h17
    have h210 : r0 17 ≠ 3 := exclude (Ne.symm (e0.2.1 16 17 rfl)) h209
    have h211 : r0 17 = 2 := only2 (r0 17) h19 h18 h210
    have h212 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h211
    have h213 : r1 17 = 3 := only3 (r1 17) h70 h72 h212
    have h214 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h213
    have h215 : r2 17 = 0 := only0 (r2 17) h92 h91 h214
    exact ⟨h73,
      h75,
      h76,
      h77,
      h78,
      h79,
      h80,
      h81,
      h82,
      h83,
      h84,
      h85,
      h86,
      h87,
      h88,
      h89,
      h90,
      h215⟩
  -- comb18r2/DZ
  · rintro src dst known ⟨r0, e0, r1, e1, r2, e2, r3, e3, r4, e4, last⟩ stop
    change r4 = dst at last
    subst dst
    have h0 : r0 0 ≠ 1 := e0.2.2.1 0 (by decide)
    have h1 : r0 0 ≠ 2 := exclude (Ne.symm (e0.1 0)) known.1
    have h2 : r0 1 ≠ 0 := exclude (Ne.symm (e0.1 1)) known.2.1
    have h3 : r0 2 ≠ 2 := exclude (Ne.symm (e0.1 2)) known.2.2.1
    have h4 : r0 3 ≠ 0 := exclude (Ne.symm (e0.1 3)) known.2.2.2.1
    have h5 : r0 4 ≠ 2 := exclude (Ne.symm (e0.1 4)) known.2.2.2.2.1
    have h6 : r0 5 ≠ 0 := exclude (Ne.symm (e0.1 5)) known.2.2.2.2.2.1
    have h7 : r0 6 ≠ 2 := exclude (Ne.symm (e0.1 6)) known.2.2.2.2.2.2.1
    have h8 : r0 7 ≠ 0 := exclude (Ne.symm (e0.1 7)) known.2.2.2.2.2.2.2.1
    have h9 : r0 8 ≠ 2 := exclude (Ne.symm (e0.1 8)) known.2.2.2.2.2.2.2.2.1
    have h10 : r0 9 ≠ 0 := exclude (Ne.symm (e0.1 9)) known.2.2.2.2.2.2.2.2.2.1
    have h11 : r0 10 ≠ 2 := exclude (Ne.symm (e0.1 10)) known.2.2.2.2.2.2.2.2.2.2.1
    have h12 : r0 11 ≠ 0 := exclude (Ne.symm (e0.1 11)) known.2.2.2.2.2.2.2.2.2.2.2.1
    have h13 : r0 12 ≠ 2 := exclude (Ne.symm (e0.1 12)) known.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14 : r0 13 ≠ 0 := exclude (Ne.symm (e0.1 13)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15 : r0 14 ≠ 2 := exclude (Ne.symm (e0.1 14)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 : r0 15 ≠ 0 := exclude (Ne.symm (e0.1 15)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17 : r0 16 ≠ 2 := exclude (Ne.symm (e0.1 16)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h18 : r0 17 ≠ 1 := e0.2.2.1 17 (by decide)
    have h19 : r0 17 ≠ 0 := exclude (Ne.symm (e0.1 17)) known.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h20 : r1 0 = 0 := e1.2.2.2 0 0 rfl
    have h24 : r1 1 = 2 := e1.2.2.2 1 2 rfl
    have h27 : r1 2 = 0 := e1.2.2.2 2 0 rfl
    have h30 : r1 3 = 2 := e1.2.2.2 3 2 rfl
    have h33 : r1 4 = 0 := e1.2.2.2 4 0 rfl
    have h36 : r1 5 = 2 := e1.2.2.2 5 2 rfl
    have h39 : r1 6 = 0 := e1.2.2.2 6 0 rfl
    have h42 : r1 7 = 2 := e1.2.2.2 7 2 rfl
    have h45 : r1 8 = 0 := e1.2.2.2 8 0 rfl
    have h48 : r1 9 = 2 := e1.2.2.2 9 2 rfl
    have h51 : r1 10 = 0 := e1.2.2.2 10 0 rfl
    have h54 : r1 11 = 2 := e1.2.2.2 11 2 rfl
    have h57 : r1 12 = 0 := e1.2.2.2 12 0 rfl
    have h60 : r1 13 = 2 := e1.2.2.2 13 2 rfl
    have h63 : r1 14 = 0 := e1.2.2.2 14 0 rfl
    have h66 : r1 15 = 2 := e1.2.2.2 15 2 rfl
    have h69 : r1 16 = 0 := e1.2.2.2 16 0 rfl
    have h70 : r1 17 ≠ 0 := exclude (Ne.symm (e1.2.1 16 17 rfl)) h69
    have h72 : r1 17 ≠ 1 := e1.2.2.1 17 (by decide)
    have h73 : r2 0 = 2 := e2.2.2.2 0 2 rfl
    have h75 : r3 0 ≠ 2 := exclude (Ne.symm (e3.1 0)) h73
    have h76 : r2 1 = 0 := e2.2.2.2 1 0 rfl
    have h77 : r3 1 ≠ 0 := exclude (Ne.symm (e3.1 1)) h76
    have h78 : r2 2 = 2 := e2.2.2.2 2 2 rfl
    have h79 : r3 2 ≠ 2 := exclude (Ne.symm (e3.1 2)) h78
    have h80 : r2 3 = 0 := e2.2.2.2 3 0 rfl
    have h81 : r3 3 ≠ 0 := exclude (Ne.symm (e3.1 3)) h80
    have h82 : r2 4 = 2 := e2.2.2.2 4 2 rfl
    have h83 : r3 4 ≠ 2 := exclude (Ne.symm (e3.1 4)) h82
    have h84 : r2 5 = 0 := e2.2.2.2 5 0 rfl
    have h85 : r3 5 ≠ 0 := exclude (Ne.symm (e3.1 5)) h84
    have h86 : r2 6 = 2 := e2.2.2.2 6 2 rfl
    have h87 : r3 6 ≠ 2 := exclude (Ne.symm (e3.1 6)) h86
    have h88 : r2 7 = 0 := e2.2.2.2 7 0 rfl
    have h89 : r3 7 ≠ 0 := exclude (Ne.symm (e3.1 7)) h88
    have h90 : r2 8 = 2 := e2.2.2.2 8 2 rfl
    have h91 : r3 8 ≠ 2 := exclude (Ne.symm (e3.1 8)) h90
    have h92 : r2 9 = 0 := e2.2.2.2 9 0 rfl
    have h93 : r3 9 ≠ 0 := exclude (Ne.symm (e3.1 9)) h92
    have h94 : r2 10 = 2 := e2.2.2.2 10 2 rfl
    have h95 : r3 10 ≠ 2 := exclude (Ne.symm (e3.1 10)) h94
    have h96 : r2 11 = 0 := e2.2.2.2 11 0 rfl
    have h97 : r3 11 ≠ 0 := exclude (Ne.symm (e3.1 11)) h96
    have h98 : r2 12 = 2 := e2.2.2.2 12 2 rfl
    have h99 : r3 12 ≠ 2 := exclude (Ne.symm (e3.1 12)) h98
    have h100 : r2 13 = 0 := e2.2.2.2 13 0 rfl
    have h101 : r3 13 ≠ 0 := exclude (Ne.symm (e3.1 13)) h100
    have h102 : r2 14 = 2 := e2.2.2.2 14 2 rfl
    have h103 : r3 14 ≠ 2 := exclude (Ne.symm (e3.1 14)) h102
    have h104 : r2 15 = 0 := e2.2.2.2 15 0 rfl
    have h105 : r3 15 ≠ 0 := exclude (Ne.symm (e3.1 15)) h104
    have h106 : r2 16 = 2 := e2.2.2.2 16 2 rfl
    have h107 : r2 17 ≠ 2 := exclude (Ne.symm (e2.2.1 16 17 rfl)) h106
    have h108 : r3 16 ≠ 2 := exclude (Ne.symm (e3.1 16)) h106
    have h109 : r2 17 ≠ 1 := e2.2.2.1 17 (by decide)
    have h110 : r3 0 ≠ 1 := e3.2.2.1 0 (by decide)
    have h111 : r3 17 ≠ 1 := e3.2.2.1 17 (by decide)
    have h112 : r4 0 = 0 := e4.2.2.2 0 0 rfl
    have h115 : r4 1 = 2 := e4.2.2.2 1 2 rfl
    have h118 : r4 2 = 0 := e4.2.2.2 2 0 rfl
    have h121 : r4 3 = 2 := e4.2.2.2 3 2 rfl
    have h124 : r4 4 = 0 := e4.2.2.2 4 0 rfl
    have h127 : r4 5 = 2 := e4.2.2.2 5 2 rfl
    have h130 : r4 6 = 0 := e4.2.2.2 6 0 rfl
    have h133 : r4 7 = 2 := e4.2.2.2 7 2 rfl
    have h136 : r4 8 = 0 := e4.2.2.2 8 0 rfl
    have h139 : r4 9 = 2 := e4.2.2.2 9 2 rfl
    have h142 : r4 10 = 0 := e4.2.2.2 10 0 rfl
    have h145 : r4 11 = 2 := e4.2.2.2 11 2 rfl
    have h148 : r4 12 = 0 := e4.2.2.2 12 0 rfl
    have h151 : r4 13 = 2 := e4.2.2.2 13 2 rfl
    have h154 : r4 14 = 0 := e4.2.2.2 14 0 rfl
    have h157 : r4 15 = 2 := e4.2.2.2 15 2 rfl
    have h160 : r4 16 = 0 := e4.2.2.2 16 0 rfl
    have h163 : r4 17 = 2 := e4.2.2.2 17 2 rfl
    have h165 : r0 0 ≠ 0 := exclude (e1.1 0) h20
    have h166 : r0 1 ≠ 2 := exclude (e1.1 1) h24
    have h167 : r0 2 ≠ 0 := exclude (e1.1 2) h27
    have h168 : r0 3 ≠ 2 := exclude (e1.1 3) h30
    have h169 : r0 4 ≠ 0 := exclude (e1.1 4) h33
    have h170 : r0 5 ≠ 2 := exclude (e1.1 5) h36
    have h171 : r0 6 ≠ 0 := exclude (e1.1 6) h39
    have h172 : r0 7 ≠ 2 := exclude (e1.1 7) h42
    have h173 : r0 8 ≠ 0 := exclude (e1.1 8) h45
    have h174 : r0 9 ≠ 2 := exclude (e1.1 9) h48
    have h175 : r0 10 ≠ 0 := exclude (e1.1 10) h51
    have h176 : r0 11 ≠ 2 := exclude (e1.1 11) h54
    have h177 : r0 12 ≠ 0 := exclude (e1.1 12) h57
    have h178 : r0 13 ≠ 2 := exclude (e1.1 13) h60
    have h179 : r0 14 ≠ 0 := exclude (e1.1 14) h63
    have h180 : r0 15 ≠ 2 := exclude (e1.1 15) h66
    have h181 : r0 16 ≠ 0 := exclude (e1.1 16) h69
    have h249 : r3 0 ≠ 0 := exclude (e4.1 0) h112
    have h250 : r3 1 ≠ 2 := exclude (e4.1 1) h115
    have h251 : r3 2 ≠ 0 := exclude (e4.1 2) h118
    have h252 : r3 3 ≠ 2 := exclude (e4.1 3) h121
    have h253 : r3 4 ≠ 0 := exclude (e4.1 4) h124
    have h254 : r3 5 ≠ 2 := exclude (e4.1 5) h127
    have h255 : r3 6 ≠ 0 := exclude (e4.1 6) h130
    have h256 : r3 7 ≠ 2 := exclude (e4.1 7) h133
    have h257 : r3 8 ≠ 0 := exclude (e4.1 8) h136
    have h258 : r3 9 ≠ 2 := exclude (e4.1 9) h139
    have h259 : r3 10 ≠ 0 := exclude (e4.1 10) h142
    have h260 : r3 11 ≠ 2 := exclude (e4.1 11) h145
    have h261 : r3 12 ≠ 0 := exclude (e4.1 12) h148
    have h262 : r3 13 ≠ 2 := exclude (e4.1 13) h151
    have h263 : r3 14 ≠ 0 := exclude (e4.1 14) h154
    have h264 : r3 15 ≠ 2 := exclude (e4.1 15) h157
    have h265 : r3 16 ≠ 0 := exclude (e4.1 16) h160
    have h266 : r3 17 ≠ 2 := exclude (e4.1 17) h163
    have h286 : r0 0 = 3 := only3 (r0 0) h165 h0 h1
    have h287 : r0 1 ≠ 3 := exclude (Ne.symm (e0.2.1 0 1 rfl)) h286
    have h288 : r0 1 = 1 := only1 (r0 1) h2 h166 h287
    have h289 : r0 2 ≠ 1 := exclude (Ne.symm (e0.2.1 1 2 rfl)) h288
    have h290 : r0 2 = 3 := only3 (r0 2) h167 h289 h3
    have h291 : r0 3 ≠ 3 := exclude (Ne.symm (e0.2.1 2 3 rfl)) h290
    have h292 : r0 3 = 1 := only1 (r0 3) h4 h168 h291
    have h293 : r0 4 ≠ 1 := exclude (Ne.symm (e0.2.1 3 4 rfl)) h292
    have h294 : r0 4 = 3 := only3 (r0 4) h169 h293 h5
    have h295 : r0 5 ≠ 3 := exclude (Ne.symm (e0.2.1 4 5 rfl)) h294
    have h296 : r0 5 = 1 := only1 (r0 5) h6 h170 h295
    have h297 : r0 6 ≠ 1 := exclude (Ne.symm (e0.2.1 5 6 rfl)) h296
    have h298 : r0 6 = 3 := only3 (r0 6) h171 h297 h7
    have h299 : r0 7 ≠ 3 := exclude (Ne.symm (e0.2.1 6 7 rfl)) h298
    have h300 : r0 7 = 1 := only1 (r0 7) h8 h172 h299
    have h301 : r0 8 ≠ 1 := exclude (Ne.symm (e0.2.1 7 8 rfl)) h300
    have h302 : r0 8 = 3 := only3 (r0 8) h173 h301 h9
    have h303 : r0 9 ≠ 3 := exclude (Ne.symm (e0.2.1 8 9 rfl)) h302
    have h304 : r0 9 = 1 := only1 (r0 9) h10 h174 h303
    have h305 : r0 10 ≠ 1 := exclude (Ne.symm (e0.2.1 9 10 rfl)) h304
    have h306 : r0 10 = 3 := only3 (r0 10) h175 h305 h11
    have h307 : r0 11 ≠ 3 := exclude (Ne.symm (e0.2.1 10 11 rfl)) h306
    have h308 : r0 11 = 1 := only1 (r0 11) h12 h176 h307
    have h309 : r0 12 ≠ 1 := exclude (Ne.symm (e0.2.1 11 12 rfl)) h308
    have h310 : r0 12 = 3 := only3 (r0 12) h177 h309 h13
    have h311 : r0 13 ≠ 3 := exclude (Ne.symm (e0.2.1 12 13 rfl)) h310
    have h312 : r0 13 = 1 := only1 (r0 13) h14 h178 h311
    have h313 : r0 14 ≠ 1 := exclude (Ne.symm (e0.2.1 13 14 rfl)) h312
    have h314 : r0 14 = 3 := only3 (r0 14) h179 h313 h15
    have h315 : r0 15 ≠ 3 := exclude (Ne.symm (e0.2.1 14 15 rfl)) h314
    have h316 : r0 15 = 1 := only1 (r0 15) h16 h180 h315
    have h317 : r0 16 ≠ 1 := exclude (Ne.symm (e0.2.1 15 16 rfl)) h316
    have h318 : r0 16 = 3 := only3 (r0 16) h181 h317 h17
    have h319 : r0 17 ≠ 3 := exclude (Ne.symm (e0.2.1 16 17 rfl)) h318
    have h320 : r0 17 = 2 := only2 (r0 17) h19 h18 h319
    have h321 : r1 17 ≠ 2 := exclude (Ne.symm (e1.1 17)) h320
    have h322 : r1 17 = 3 := only3 (r1 17) h70 h72 h321
    have h323 : r2 17 ≠ 3 := exclude (Ne.symm (e2.1 17)) h322
    have h324 : r2 17 = 0 := only0 (r2 17) h109 h107 h323
    have h325 : r3 17 ≠ 0 := exclude (Ne.symm (e3.1 17)) h324
    have h326 : r3 0 = 3 := only3 (r3 0) h249 h110 h75
    have h327 : r3 1 ≠ 3 := exclude (Ne.symm (e3.2.1 0 1 rfl)) h326
    have h328 : r3 1 = 1 := only1 (r3 1) h77 h250 h327
    have h329 : r3 2 ≠ 1 := exclude (Ne.symm (e3.2.1 1 2 rfl)) h328
    have h330 : r3 2 = 3 := only3 (r3 2) h251 h329 h79
    have h331 : r3 3 ≠ 3 := exclude (Ne.symm (e3.2.1 2 3 rfl)) h330
    have h332 : r3 3 = 1 := only1 (r3 3) h81 h252 h331
    have h333 : r3 4 ≠ 1 := exclude (Ne.symm (e3.2.1 3 4 rfl)) h332
    have h334 : r3 4 = 3 := only3 (r3 4) h253 h333 h83
    have h335 : r3 5 ≠ 3 := exclude (Ne.symm (e3.2.1 4 5 rfl)) h334
    have h336 : r3 5 = 1 := only1 (r3 5) h85 h254 h335
    have h337 : r3 6 ≠ 1 := exclude (Ne.symm (e3.2.1 5 6 rfl)) h336
    have h338 : r3 6 = 3 := only3 (r3 6) h255 h337 h87
    have h339 : r3 7 ≠ 3 := exclude (Ne.symm (e3.2.1 6 7 rfl)) h338
    have h340 : r3 7 = 1 := only1 (r3 7) h89 h256 h339
    have h341 : r3 8 ≠ 1 := exclude (Ne.symm (e3.2.1 7 8 rfl)) h340
    have h342 : r3 8 = 3 := only3 (r3 8) h257 h341 h91
    have h343 : r3 9 ≠ 3 := exclude (Ne.symm (e3.2.1 8 9 rfl)) h342
    have h344 : r3 9 = 1 := only1 (r3 9) h93 h258 h343
    have h345 : r3 10 ≠ 1 := exclude (Ne.symm (e3.2.1 9 10 rfl)) h344
    have h346 : r3 10 = 3 := only3 (r3 10) h259 h345 h95
    have h347 : r3 11 ≠ 3 := exclude (Ne.symm (e3.2.1 10 11 rfl)) h346
    have h348 : r3 11 = 1 := only1 (r3 11) h97 h260 h347
    have h349 : r3 12 ≠ 1 := exclude (Ne.symm (e3.2.1 11 12 rfl)) h348
    have h350 : r3 12 = 3 := only3 (r3 12) h261 h349 h99
    have h351 : r3 13 ≠ 3 := exclude (Ne.symm (e3.2.1 12 13 rfl)) h350
    have h352 : r3 13 = 1 := only1 (r3 13) h101 h262 h351
    have h353 : r3 14 ≠ 1 := exclude (Ne.symm (e3.2.1 13 14 rfl)) h352
    have h354 : r3 14 = 3 := only3 (r3 14) h263 h353 h103
    have h355 : r3 15 ≠ 3 := exclude (Ne.symm (e3.2.1 14 15 rfl)) h354
    have h356 : r3 15 = 1 := only1 (r3 15) h105 h264 h355
    have h357 : r3 16 ≠ 1 := exclude (Ne.symm (e3.2.1 15 16 rfl)) h356
    have h358 : r3 16 = 3 := only3 (r3 16) h265 h357 h108
    have h359 : r3 17 ≠ 3 := exclude (Ne.symm (e3.2.1 16 17 rfl)) h358
    exact empty (r3 17) h325 h111 h266 h359

end comb18r2

end Strip.Cuts
