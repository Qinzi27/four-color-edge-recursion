import Strip.Sharp

/-!
# Reduce the two gap slopes to just one upper estimate per width

Seven is a convenient fixed lower cutoff for both two-colour
constructions. A finite prefix can always be absorbed in the constant.
-/

namespace Strip.Focus

open Grid Widths

def Ceiling (n : Nat) (a b : Int) : Prop :=
  ∃ C : Int, ∀ m : Nat, 7 ≤ m → m % 2 = 1 →
    Affine.residual (heightMax n 2) a b m ≤ C

theorem reduce15 (data : Inputs) :
    Tail (Affine.residual (gap 15) 1 1) ↔ Ceiling 15 9 1 := by
  have rates := (Sharp.of15 data 3 (by decide)).1
  constructor
  · intro tail
    obtain ⟨C, bd⟩ := tail_bound tail
    refine ⟨C, ?_⟩
    intro m hm odd
    have lo := (bd m odd).1
    have hi := (rates m (by omega) odd).2
    unfold Affine.residual at lo hi ⊢
    unfold gap at lo
    omega
  · rintro ⟨C, bd⟩
    apply grid_bounded 15 (by decide) 1 1
    refine ⟨max 7 (C + 8), 7, ?_⟩
    intro m hm odd
    have high := bd m hm odd
    have low := (lower15 data m (by omega) odd).1
    rw [two15, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)] at low
    obtain ⟨a, b⟩ := rates m (by omega) odd
    unfold Affine.residual at a b high ⊢
    unfold gap
    unfold heightMax at a b high ⊢
    omega

theorem reduce18 (data : Inputs) :
    Tail (Affine.residual (gap 18) 2 3) ↔ Ceiling 18 34 3 := by
  have rates := (Sharp.of18 data 3 (by decide)).1
  constructor
  · intro tail
    obtain ⟨C, bd⟩ := tail_bound tail
    refine ⟨C, ?_⟩
    intro m hm odd
    have lo := (bd m odd).1
    have hi := (rates m (by omega) odd).2
    unfold Affine.residual at lo hi ⊢
    unfold gap at lo
    omega
  · rintro ⟨C, bd⟩
    apply grid_bounded 18 (by decide) 2 3
    refine ⟨max 56 (C + 30), 7, ?_⟩
    intro m hm odd
    have high := bd m hm odd
    have low := (lower18 data m (by omega) odd).1
    rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)] at low
    obtain ⟨a, b⟩ := rates m (by omega) odd
    unfold Affine.residual at a b high ⊢
    unfold gap
    unfold heightMax at a b high ⊢
    split at low <;> omega

end Strip.Focus
