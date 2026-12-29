import Strip.CornerSum
import Strip.CornerSharp

/-!
# Equality at a short end of an eighteen-column board

A horizontal edge forces a right angle. Even when its opposite pin is
at the open cut, that pin still incurs a charge. The two unused columns
contribute separately. Thus a total of six in eight rows forces the
whole amount into the boundary row.
-/

namespace Strip.CornerEnd
open Grid Prune Cells CornerCost CornerGrid CornerSharp CornerSum RowLedger

set_option maxHeartbeats 2000000
variable {w : Board} {T P F : Sites} {v : Bool}

theorem payFour (f : Point → Nat) (ps : List Point)
    (hit : CornerSharp.four (flag f 1) (flag f 2) ps) : 4 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|h
    · exact Nat.add_le_add (show 2 ≤ f (i,j) from of_decide_eq_true b) ((credit _ _).2.1 u)
    · exact Nat.add_le_add (show 1 ≤ f (i,j) from of_decide_eq_true a) ((credit _ _).2.2 u)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem budget (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (eq : ends w T v = 6) :
    (∀ h, (cells.map (charge w T v h)).sum = 3) ∧
    (axis.map (fun i => core w T (yAt w.length v i))).sum = 0 := by
  have s := pair w T v axis
  change (cells.map (charge w T v false)).sum + (cells.map (charge w T v true)).sum +
    _ = ends w T v at s
  have a := lower L big many v false
  have b := lower L big many v true
  exact ⟨fun h => by cases h <;> omega,by omega⟩

private theorem extract (p : Nat → Prop) (h : eight p) (j : Nat) (l : 1 ≤ j)
    (u : j ≤ 8) : p j := by
  rcases h with ⟨⟨h1,h2,h3,h4,h5,h6,h7⟩,h8⟩
  have c : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem cornerBend (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (eq : ends w T v = 6)
    {x z : Cell 18} (level : x.1 = yAt w.length v 2) (b : x ∈ Angles.bends T z)
    (h : Bool) (j : Nat) (jl : 1 ≤ j) (ju : j ≤ 8) (c : z.2 = xAt h j) :
    False := by
  obtain ⟨_,dy,dx,ra,ca⟩ := Angles.mem_bends.mp b
  have pin := Angles.opposite L.core b
  have nt : z ∉ T := fun mem => (L.core.sub z mem).2 pin
  have pos : 0 < (Angles.bends T z).length := List.length_pos_iff_exists_mem.mpr ⟨x,b⟩
  have deg := Angles.pin L.core pin
  have pay : 1 ≤ fee w T z := by simp only [fee,if_neg nt]; split <;> omega
  obtain ⟨i,h13,y⟩ : ∃ i : Nat, (i = 1 ∨ i = 3) ∧ z.1 = yAt w.length v i := by
    simp only [or_and_right,exists_or,exists_eq_left]
    cases v <;> simp [yAt] at level ⊢ <;> omega
  have no := (budget L big many eq).1 h
  have both := (tight _ _ _ (localRules L big many v h)
    (fun hit => by have u := payFour _ _ hit; omega)).1
  have gh := extract _ both j jl ju
  have g : guardFee (mark w.length T v h) (flag (charge w T v h) 1) i j := by
    rcases h13 with rfl|rfl
    · exact gh.1
    · exact gh.2
  have siteEq : cell w.length v h i j = z := Prod.ext y.symm c.symm
  have u : mark w.length T v h i j = false := by simp [mark,siteEq,nt]
  have d : mark w.length T v h 2 j = true := by
    have a : cell w.length v h 2 j = Angles.colArm z x := Prod.ext level.symm c.symm
    simp [mark,a,ca,show 0 < j by omega]
  have hori : (1 < j ∧ x.2 = xAt h (j-1)) ∨ x.2 = xAt h (j+1) := by
    rw [c] at dx
    cases h <;> simp [xAt,Fin.ext_iff] at dx ⊢ <;> omega
  have nei : mark w.length T v h i (j-1) = true ∨ mark w.length T v h i (j+1) = true := by
    have ip : 0 < i := by omega
    rcases hori with ⟨l,a⟩|a
    · left
      have e : cell w.length v h i (j-1) = Angles.rowArm z x := Prod.ext y.symm a.symm
      simp [mark,ip,e,ra,show 0 < j-1 by omega]
    · right
      have e : cell w.length v h i (j+1) = Angles.rowArm z x := Prod.ext y.symm a.symm
      simp [mark,ip,e,ra]
  have bad := g u d nei
  have yes : flag (charge w T v h) 1 i j = true :=
    decide_eq_true (show 1 ≤ charge w T v h (i,j) by
      unfold charge
      change 1 ≤ fee w T (cell w.length v h i j)
      rwa [siteEq])
  exact Bool.noConfusion (yes.symm.trans bad)

theorem noBend (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (eq : ends w T v = 6)
    {x z : Cell 18} (level : x.1 = yAt w.length v 2) (b : x ∈ Angles.bends T z) :
    False := by
  by_cases left : z.2.val < 8
  · exact cornerBend L big many eq level b false (z.2.val+1) (by omega) (by omega)
      (by apply Fin.ext; simp [xAt] <;> omega)
  by_cases right : 10 ≤ z.2.val
  · exact cornerBend L big many eq level b true (18-z.2.val) (by omega) (by omega)
      (by apply Fin.ext; simp [xAt] <;> omega)
  have zero := (budget L big many eq).2
  have dy := (Angles.mem_bends.mp b).2.1
  have pin := Angles.opposite L.core b
  have nt : z ∉ T := fun mem => (L.core.sub z mem).2 pin
  have pos : 0 < (Angles.bends T z).length := List.length_pos_iff_exists_mem.mpr ⟨x,b⟩
  have deg := Angles.pin L.core pin
  have pay : 1 ≤ fee w T z := by simp only [fee,if_neg nt]; split <;> omega
  have a : z.1 = yAt w.length v 1 ∨ z.1 = yAt w.length v 3 := by
    cases v <;> simp [yAt] at level ⊢ <;> omega
  have c : z.2 = 8 ∨ z.2 = 9 := by
    change z.2 = ⟨8,by decide⟩ ∨ z.2 = ⟨9,by decide⟩
    simp only [Fin.ext_iff]
    omega
  simp only [axis,List.map_cons,List.sum_cons,core] at zero
  change 1 ≤ fee w T (z.1,z.2) at pay
  rcases a with a|a <;> rcases c with c|c <;> rw [a,c] at pay <;> omega

theorem boundary (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 72 < countWord w) (eq : ends w T v = 6) :
    6 ≤ row w T (yAt w.length v 1) := by
  have hit (h : Bool) : 3 ≤ (axis.map (fun j =>
      fee w T (yAt w.length v 1,xAt h j))).sum := by
    have le := (budget L big (by omega) eq).1 h
    have g := (tight _ _ _ (localRules L big (by omega) v h)
      (fun hit => by have u := payFour _ _ hit; omega)).2
    have flatH (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 7)
        (u : mark w.length T v h 2 j = true) :
        mark w.length T v h 2 (j+1) = false := by
      apply Bool.eq_false_iff.mpr
      intro r
      have t := (of_decide_eq_true u).2.2
      have s := (of_decide_eq_true r).2.2
      have a : (xAt h j).val+1 = (xAt h (j+1)).val ∨
          (xAt h (j+1)).val+1 = (xAt h j).val := by cases h <;> simp [xAt] <;> omega
      rcases a with a|a
      · obtain ⟨z,x,y,b⟩ := angleOfEdge L many a t s
        exact noBend L big (by omega) eq y b
      · obtain ⟨z,x,y,b⟩ := angleOfEdge L many a s t
        exact noBend L big (by omega) eq y b
    have a := g ⟨flatH 1 (by decide) (by decide),flatH 2 (by decide) (by decide),
      flatH 3 (by decide) (by decide),flatH 4 (by decide) (by decide),
      flatH 5 (by decide) (by decide),flatH 6 (by decide) (by decide),
      flatH 7 (by decide) (by decide)⟩
    have b := (credit _ _).2.2 a
    rw [line,List.map_map] at b
    exact b
  have a := hit false
  have b := hit true
  have c := cols w T (yAt w.length v 1)
  omega

end Strip.CornerEnd
