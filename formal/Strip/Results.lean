import Strip.Rays
import Strip.Lower

/-!
# Gap results with every lower certificate supplied

Only the last three statements depend on a geometric upper bound.
No hypothesis about a state scan occurs in the two alternatives.
-/

namespace Strip.Results

open Grid Widths Affine

theorem upper15 (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    residual (gap 15) 1 1 m ≤ 6 - (extra15 m : Int) :=
  Rays.upper15 Lower.inputs m hm odd

theorem upper18 (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    residual (gap 18) 2 3 m ≤
      (if m%3 = 0 then -9 else if m%3 = 1 then 25 else 53) - 3*(extra18 m : Int) :=
  Rays.upper18 Lower.inputs m hm odd

theorem alternative15 :
    Rays.Descends (residual (gap 15) 1 1) ∧
      (¬ Tail (residual (gap 15) 1 1) ↔ Rays.Falling (residual (gap 15) 1 1)) :=
  Rays.of15 Lower.inputs

theorem alternative18 :
    Rays.Descends (residual (gap 18) 2 3) ∧
      (¬ Tail (residual (gap 18) 2 3) ↔ Rays.Falling (residual (gap 18) 2 3)) :=
  Rays.of18 Lower.inputs

theorem bounds18 (h : Structural.Charge) (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -36 ≤ residual (gap 18) 2 3 m ∧ residual (gap 18) 2 3 m ≤ 53 := by
  have high := Structural.charge_iff.mp h m hm odd
  have low := ((Lower.rate18 3 (by decide)).1 m (by omega) odd).1
  have hi := upper18 m hm odd
  constructor
  · unfold residual at low ⊢
    unfold gap
    unfold heightMax at low ⊢
    omega
  · split at hi
    · omega
    · split at hi <;> omega

theorem exact18 (h : Structural.Charge)
    (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) (div : m%3 = 0) :
    optimum 18 2 m = 34*(m/3)+2 := by
  have high := Structural.charge_iff.mp h m hm odd
  have low := (Lower.all18 m (by omega) odd).1
  rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega),
    if_neg (show m % 3 ≠ 2 by omega)] at low
  omega

theorem tail18 (h : Structural.Charge) : Tail (residual (gap 18) 2 3) := by
  apply Lower.criterion18.mpr
  refine ⟨6, ?_⟩
  intro m hm odd
  have bd := Structural.charge_iff.mp h m hm odd
  unfold residual heightMax
  omega

end Strip.Results
