import Strip.Ledger
import Strip.Widths

/-!
# Consequences of an eighteen-column row account

The lower certificates and the geometric coverage condition have
separate roles. The divisibility result needs neither of them and
does not assert that six itself works.
-/

namespace Strip.Combining

open Grid Widths

/-- Write x = H₃ - 12m and y = 3H₂ - 34m. Then 3Δ - 2m = 3x - y.
The three-colour bound gives -10 ≤ x ≤ 0. The row account gives
y ≤ 6. The three lower witnesses give y ≥ 6, -28, -56 according
to the three remainders, before the extra positive corrections. -/
theorem bounds18 (data : Inputs) (h : Ledger.Coverage)
    (m : Nat) (hm : 7 ≤ m) (odd : m % 2 = 1) :
    -36 ≤ Affine.residual (gap 18) 2 3 m ∧
      Affine.residual (gap 18) 2 3 m ≤ 56 := by
  have high := Ledger.upper18 h m hm odd
  have low := (lower18 data m (by omega) odd).1
  rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)] at low
  obtain ⟨a, b⟩ := (Sharp.of18 data 3 (by decide)).1 m (by omega) odd
  unfold Affine.residual at a b ⊢
  unfold gap
  unfold heightMax at a b ⊢
  split at low <;> omega

/-- At m = 3q the horizontal comb attains all 34q + 2 available pins. -/
theorem exact18 (data : Inputs) (h : Ledger.Coverage)
    (m : Nat) (hm : 7 ≤ m) (odd : m % 2 = 1) (div : m % 3 = 0) :
    optimum 18 2 m = 34*(m/3) + 2 := by
  have high := Ledger.upper18 h m hm odd
  have low := (lower18 data m (by omega) odd).1
  rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega),
    if_neg (show m % 3 ≠ 2 by omega)] at low
  omega

theorem tail18 (data : Inputs) (h : Ledger.Coverage) :
    Tail (Affine.residual (gap 18) 2 3) :=
  (Focus.reduce18 data).mpr (Ledger.ceiling18 h)

/-- At any odd starting height in the tail the integral gain z obeys
3z = 2P. Since P is even, z - P/2 is an integral witness for P/6. -/
theorem dvd18 (B P : Nat) (even : P % 2 = 0)
    (period : Cycles.OddFrom (Affine.residual (gap 18) 2 3) B P) :
    6 ∣ P := by
  let m := 2*B + 3
  have step := period m (by dsimp [m]; omega) (by dsimp [m]; omega)
  unfold Affine.residual at step
  let z := gap 18 (m+P) - gap 18 m
  have rel : 3*z = 2*(P : Int) := by
    dsimp [z]
    omega
  have six : (P : Int) = 6*(z - ((P/2 : Nat) : Int)) := by omega
  refine ⟨(z - ((P/2 : Nat) : Int)).toNat, ?_⟩
  omega

end Strip.Combining
