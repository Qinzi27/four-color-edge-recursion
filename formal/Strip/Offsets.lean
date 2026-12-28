import Strip.Eighteen

/-!
# How far the width-eighteen constructions can fall below the optima

Both deficits are signed to avoid truncated subtraction. They are
nonnegative at every legal height by the lower certificates. Equality
of the two deficits suffices for the gap formula. Constancy of their
difference along each of three progressions suffices for the six-row
recurrence. The final theorem establishes an eventual period for this
difference without assuming the six-row recurrence.
-/

namespace Strip.Offsets

open Grid Widths

noncomputable def d2 (m : Nat) : Int := heightMax 18 2 m - two18 m

noncomputable def d3 (m : Nat) : Int := heightMax 18 3 m - three18 m

noncomputable def diff (m : Nat) : Int := d3 m - d2 m

/-- The three values before the extra fixed witnesses are obtained by
dividing 0, 34 and 62 by 3 and rounding down. -/
def room (m : Nat) : Int :=
  (if m%3 = 0 then 0 else if m%3 = 1 then 11 else 20) - (extra18 m : Int)

theorem twoBounds (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    0 ≤ d2 m ∧ d2 m ≤ room m := by
  unfold d2 heightMax
  constructor
  · have lo := (Lower.all18 m (by omega) odd).1
    omega
  · have hi := Eighteen.ceiling m hm odd
    rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)]
    unfold room
    by_cases r : m%3 = 2
    · rw [if_pos r, if_neg (show m%3 ≠ 0 by omega), if_neg (show m%3 ≠ 1 by omega)]
      omega
    · rw [if_neg r]
      by_cases h : m%3 = 0
      · rw [if_pos h]
        omega
      · rw [if_neg h, if_pos (show m%3 = 1 by omega)]
        omega

theorem threeBounds (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    0 ≤ d3 m ∧ d3 m ≤ 9 - (bonus18 m : Int) := by
  unfold d3 heightMax
  constructor
  · have lo := (Lower.all18 m (by omega) odd).2
    omega
  · have hi := (Structural.strips m 3 (by omega) (by decide)).2
    rw [three18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)]
    omega

theorem diffBounds (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -room m ≤ diff m ∧ diff m ≤ 9 - (bonus18 m : Int) := by
  obtain ⟨a,b⟩ := twoBounds m hm odd
  obtain ⟨c,d⟩ := threeBounds m hm odd
  unfold diff
  omega

/-- This identity compares the actual optima with the explicit formula
at every height from three, including all exceptional heights. -/
theorem decompose (m : Nat) (hm : 3 ≤ m) :
    gap 18 m = Concrete.gap18 m + diff m := by
  rw [← Widths.subtract18 m hm]
  unfold gap diff d3 d2
  omega

theorem exact_iff (m : Nat) (hm : 3 ≤ m) :
    gap 18 m = Concrete.gap18 m ↔ d3 m = d2 m := by
  rw [decompose m hm]
  unfold diff
  omega

/-- At odd multiples of three the two-colour deficit vanishes, so a
single three-colour upper bound is necessary and sufficient. -/
theorem multiples_iff (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) (div : m%3 = 0) :
    gap 18 m = Concrete.gap18 m ↔ optimum 18 3 m ≤ three18 m := by
  obtain ⟨a,b⟩ := twoBounds m hm odd
  rw [room, if_pos div] at b
  have zero : d2 m = 0 := by omega
  rw [exact_iff m (by omega), zero]
  have lo := (Lower.all18 m (by omega) odd).2
  unfold d3 heightMax
  omega

/-- For a shift by 6k the proposed formula gains 4k. The actual gap
has precisely this gain if and only if the correction is unchanged. -/
theorem shift_iff (m k : Nat) (hm : 25 ≤ m) (odd : m%2 = 1) :
    gap 18 (m+6*k) = gap 18 m + 4*(k : Int) ↔ diff (m+6*k) = diff m := by
  have per := (Concrete.width18.periods 25 6 (by decide) (by decide)
    (by decide) (by decide)).mpr ⟨Nat.le_refl _, Nat.dvd_refl _⟩
  have eq := Concrete.multiple per (by decide) k m hm odd
  unfold Concrete.errorNum at eq
  rw [decompose (m+6*k) (by omega), decompose m (by omega)]
  omega

theorem step_iff (m : Nat) (hm : 25 ≤ m) (odd : m%2 = 1) :
    gap 18 (m+6) = gap 18 m + 4 ↔ diff (m+6) = diff m := by
  simpa using shift_iff m 1 hm odd

theorem six_iff :
    (∀ m : Nat, 25 ≤ m → m%2 = 1 → gap 18 (m+6) = gap 18 m + 4) ↔
      ∀ b : Nat, 25 ≤ b → b ≤ 29 → b%2 = 1 → ∀ i : Nat, diff (b+6*i) = diff b := by
  constructor
  · intro step b lo _ odd i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ((step_iff (b+6*i) (by omega) (by omega)).mp
        (step _ (by omega) (by omega))).trans ih
  · intro along m hm odd
    apply (step_iff m hm odd).mpr
    let b := 25 + (m-25)%6
    let i := (m-25)/6
    have rep : m = b+6*i := by dsimp [b,i]; omega
    have bounds : 25 ≤ b ∧ b ≤ 30 := by dsimp [b]; omega
    have all := along b bounds.1 (by omega) (by omega)
    have now := all i
    have later := all (i+1)
    rw [Nat.mul_succ, ← Nat.add_assoc] at later
    rw [rep]
    exact later.trans now.symm

theorem periodic : Tail diff := by
  obtain ⟨B,k,_,_,pos,gain⟩ := Eighteen.recurrence
  apply tail_of_period (B := max B 25) (L := 6*k) (by omega) (by omega)
  intro m hm odd
  exact (shift_iff m k (by omega) odd).mp (gain m (by omega) odd)

end Strip.Offsets
