import Strip.Residues

/-!
# Necessary and sufficient finite test for the sharp gap period

There is no separate requirement that either individual optimum attain
a proposed formula. A discrepancy in one maximum may cancel a discrepancy
in the other. The test uses the difference of two finite maxima.
-/
namespace Strip.GapTest
open Grid Concrete Residues Neutral

/-- All board tests in Result concern heights strictly below start.
The potentially larger arguments only select integer residues. -/
def Check : Prop :=
  Endpoint.Last ∧ ∀ m, 25 ≤ m → m < start+period → m%2 = 1 →
    ∀ v, Result m v → Result (m+6) v

/-- Pick the unique representative in the full period beginning at start. -/
theorem fold (m : Nat) (hi : start ≤ m) (odd : m%2 = 1) :
    ∃ n, start ≤ n ∧ n < start+period ∧ n%2=1 ∧
      errorNum (gap 18) 2 3 m = errorNum (gap 18) 2 3 n ∧
      errorNum (gap 18) 2 3 (m+6) = errorNum (gap 18) 2 3 (n+6) := by
  let n := start + (m-start)%period
  have range := Nat.mod_lt (m-start) period_pos
  have lo : start ≤ n := Nat.le_add_right _ _
  have eq : n%period = m%period := by
    unfold n
    rw [Nat.add_mod_mod,Nat.add_sub_of_le hi]
  have dvd := Nat.dvd_of_mod_eq_zero period_even
  have par : n%2=1 := by rw [← Nat.mod_mod_of_dvd n dvd,eq,Nat.mod_mod_of_dvd m dvd,odd]
  refine ⟨n,lo,by unfold n; omega,par,error_same hi lo odd par eq.symm,
    error_same (by omega) (by omega) (by omega) (by omega) ?_⟩
  rw [Nat.add_mod,Nat.add_mod n,eq]

theorem criterion : Check ↔ Profile (gap 18) 2 3 25 6 4 := by
  rw [Endpoint.criterion]
  constructor
  · rintro ⟨bad,test⟩
    refine ⟨?_,bad⟩
    intro m lo odd
    have small (n : Nat) (a : 25 ≤ n) (b : n < start+period) (o : n%2=1) :
        errorNum (gap 18) 2 3 (n+6) = errorNum (gap 18) 2 3 n :=
      ((result (by omega : (n+6)%2=1)).mp (test n a b o _ ((result o).mpr rfl))).symm
    have same : errorNum (gap 18) 2 3 (m+6) = errorNum (gap 18) 2 3 m := by
      by_cases hi : start ≤ m
      · obtain ⟨n,a,b,o,x,y⟩ := fold m hi odd
        exact y.trans ((small n (Nat.le_trans early (Nat.le_trans large a)) b o).trans x.symm)
      exact small m lo (by omega) odd
    unfold errorNum at same
    omega
  · rintro ⟨step,bad⟩
    refine ⟨bad,?_⟩
    intro m lo _ odd v atM
    have before := (result odd).mp atM
    have gain := step m lo odd
    apply (result (by omega : (m+6)%2=1)).mpr
    unfold errorNum at before ⊢
    omega

/-- In particular the test is necessary even if only the classification
of all valid starts and periods, without any score formula, is known. -/
theorem iff_periods : Check ↔
    ∀ B t : Nat, 3 ≤ B → B%2=1 → 0 < t → t%2=0 →
      (PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t) := by
  constructor
  · exact fun h => (criterion.mp h).periods
  intro all
  have base := (all 25 6 (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨Nat.le_refl _,Nat.dvd_refl _⟩
  apply criterion.mpr
  refine ⟨by decide,by decide,?_,all⟩
  intro m lo odd
  have eq := base m lo odd
  unfold errorNum at eq
  omega

end Strip.GapTest
