import Strip.Structural

/-!
# A one-sided obstruction to a periodic gap

The upper estimates use corner costs and lower witnesses only.
If the periodicity claim fails, an entire arithmetic progression
of odd heights exhibits an exact integral drop at every step.
-/

namespace Strip.Rays

open Grid Widths Affine

def Falling (f : Nat → Int) : Prop :=
  ∃ m L : Nat, 7 ≤ m ∧ m % 2 = 1 ∧ 0 < L ∧ L % 2 = 0 ∧
    ∃ d : Int, 0 < d ∧ ∀ k : Nat, f (m + L*k) = f m - (k : Int)*d

def Descends (f : Nat → Int) : Prop :=
  ∃ B L : Nat, 0 < L ∧ L % 2 = 0 ∧
    ∀ m : Nat, B ≤ m → m%2 = 1 → f (m+L) ≤ f m

private theorem excludes {f : Nat → Int} (fall : Falling f) : ¬ Tail f := by
  rintro h
  obtain ⟨C, bound⟩ := tail_bound h
  obtain ⟨m, L, _, odd, _, even, d, pos, eq⟩ := fall
  let k := (C + f m + 1).toNat
  have parity : (m+L*k)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, even, odd]
    simp
  have lo := (bound (m+L*k) parity).1
  rw [eq] at lo
  have big : (k : Int) ≤ (k : Int)*d := by
    have a := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ d by omega)
      (show (0 : Int) ≤ (k : Int) by omega)
    simpa using a
  have size : C + f m + 1 ≤ (k : Int) := by dsimp [k]; omega
  omega

theorem alternative {f : Nat → Int} {B L : Nat} (stable : Stable f B L)
    (pos : 0 < L) (even : L%2 = 0) (C : Int)
    (high : ∀ m : Nat, 7 ≤ m → m%2 = 1 → f m ≤ C) :
    Descends f ∧ (¬ Tail f ↔ Falling f) := by
  have down (m : Nat) (hm : max B 7 ≤ m) (odd : m%2 = 1) : f (m+L) ≤ f m := by
    have valid (i : Nat) : (m+L*i)%2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, even, odd]
      simp
    have s := noRise f m L C (fun i => high _ (by omega) (valid i))
      (fun _ => Int.le_of_eq (stable _ (by omega)).symm)
    unfold diff at s
    omega
  refine ⟨⟨max B 7, L, pos, even, down⟩, ?_, excludes⟩
  intro no
  apply Classical.byContradiction
  intro none
  apply no
  apply tail_of_period (B := max B 7) pos even
  intro m hm odd
  have le := down m hm odd
  by_cases e : f (m+L) = f m
  · exact e
  · exfalso
    apply none
    refine ⟨m, L, by omega, odd, pos, even, -(diff f L m), ?_, ?_⟩
    · unfold diff
      omega
    · intro k
      rw [increment stable m (by omega) k, Int.mul_neg]
      omega

theorem upper15 (data : Inputs) (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    residual (gap 15) 1 1 m ≤ 6 - (extra15 m : Int) := by
  have low := (lower15 data m (by omega) odd).1
  rw [two15, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)] at low
  have high := (Structural.strips m 3 (by omega) (by decide)).1
  unfold residual gap heightMax
  omega

theorem upper18 (data : Inputs) (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    residual (gap 18) 2 3 m ≤
      (if m%3 = 0 then -9 else if m%3 = 1 then 25 else 53) - 3*(extra18 m : Int) := by
  have low := (lower18 data m (by omega) odd).1
  rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)] at low
  have high := (Structural.strips m 3 (by omega) (by decide)).2
  unfold residual gap heightMax
  split at low <;> split <;> first | omega | (split <;> omega)

theorem of15 (data : Inputs) :
    Descends (residual (gap 15) 1 1) ∧
      (¬ Tail (residual (gap 15) 1 1) ↔ Falling (residual (gap 15) 1 1)) := by
  obtain ⟨B, L, pos, even, stable⟩ := gap_affine 15 (by decide)
  apply alternative (residual_stable stable 1 1) pos even 6
  intro m hm odd
  have hi := upper15 data m hm odd
  omega

theorem of18 (data : Inputs) :
    Descends (residual (gap 18) 2 3) ∧
      (¬ Tail (residual (gap 18) 2 3) ↔ Falling (residual (gap 18) 2 3)) := by
  obtain ⟨B, L, pos, even, stable⟩ := gap_affine 18 (by decide)
  apply alternative (residual_stable stable 2 3) pos even 53
  intro m hm odd
  have hi := upper18 data m hm odd
  split at hi
  · omega
  · split at hi <;> omega

end Strip.Rays
