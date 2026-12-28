import Strip.Offsets

/-!
# A sharp onset criterion using just one exceptional step

The six-row recurrence on the proposed tail and its failure at 23
classify every possible odd start and every positive even period.
One joint upper bound suffices to show the failure. No such upper
bound is assumed in the equivalence below.
-/

namespace Strip.Endpoint

open Grid Concrete

def Six : Prop :=
  ∀ m : Nat, 25 ≤ m → m%2 = 1 → gap 18 (m+6) = gap 18 m + 4

def Last : Prop := gap 18 29 ≠ gap 18 23 + 4

theorem criterion :
    Profile (gap 18) 2 3 25 6 4 ↔ Six ∧ Last := by
  constructor
  · intro p
    refine ⟨p.step, ?_⟩
    intro eq
    have h : PeriodFrom (gap 18) 2 3 23 6 := by
      intro m ge odd
      unfold errorNum
      by_cases late : 25 ≤ m
      · have gain := p.step m late odd
        omega
      · have same : m = 23 := by omega
        subst m
        rw [show 23+6 = (29 : Nat) by decide]
        omega
    have bad := (p.periods 23 6 (by decide) (by decide) (by decide) (by decide)).mp h
    omega
  · rintro ⟨step, bad⟩
    refine certify (by decide) (by decide) step ?_ ?_
    · refine Or.inr ⟨23, by decide, by decide, ?_⟩
      unfold errorNum
      rw [show 23+6 = (29 : Nat) by decide]
      intro h
      apply bad
      omega
    · intro B t _ _ _ even hp
      exact Combining.dvd18 B t even hp

/-- The two useful lower bounds are already proved on actual boards. -/
theorem opposite : 582 ≤ optimum 18 3 29 + optimum 18 2 23 := by
  have a := (Lower.all18 29 (by decide) (by decide)).2
  have b := (Lower.all18 23 (by decide) (by decide)).1
  change 338 ≤ optimum 18 3 29 at a
  change 244 ≤ optimum 18 2 23 at b
  omega

theorem jump (cap : optimum 18 3 23 + optimum 18 2 29 ≤ 577) :
    gap 18 23 + 5 ≤ gap 18 29 := by
  have lo := opposite
  unfold gap heightMax
  omega

theorem sufficient (step : Six)
    (cap : optimum 18 3 23 + optimum 18 2 29 ≤ 577) :
    Profile (gap 18) 2 3 25 6 4 := by
  refine criterion.mpr ⟨step, ?_⟩
  have lower := jump cap
  unfold Last
  omega

/-- A test using only the signed corrections. The proposed gaps
at heights 23 and 29 are 22 and 28, so the forbidden difference is 2. -/
theorem offsets :
    Profile (gap 18) 2 3 25 6 4 ↔
      (∀ b : Nat, 25 ≤ b → b ≤ 29 → b%2 = 1 → ∀ i : Nat,
        Offsets.diff (b+6*i) = Offsets.diff b) ∧
      Offsets.diff 23 ≠ Offsets.diff 29 + 2 := by
  rw [criterion, Six, Offsets.six_iff]
  unfold Last
  rw [Offsets.decompose 29 (by decide), Offsets.decompose 23 (by decide),
    show gap18 29 = 28 by decide, show gap18 23 = 22 by decide]
  have e : (28 + Offsets.diff 29 ≠ 22 + Offsets.diff 23 + 4) ↔
      Offsets.diff 23 ≠ Offsets.diff 29 + 2 := by omega
  rw [e]

end Strip.Endpoint
