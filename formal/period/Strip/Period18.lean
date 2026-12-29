import Strip.PackRows
import Strip.SixPeriod
import Strip.Ten

/-!
# The exact least eventual row shift at width eighteen

All heights below are heights in rows. The starting point of the
eventual law is not fixed by the proof of the least shift.
-/
namespace Strip.Period18
open Grid Concrete TwentyChecks

theorem two (m : Nat) (ge : 79 ≤ m) (odd : m%2=1) :
    optimum 18 2 (m+6) = optimum 18 2 m + 68 :=
  SixPeriod.two PackRows.densityWide m ge odd

theorem step (m : Nat) (ge : 81 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 :=
  SixPeriod.step PackRows.densityWide m ge odd

theorem least (t : Nat) (pos : 0 < t) (even : t%2=0) :
    (∃ B, 3 ≤ B ∧ B%2=1 ∧ PeriodFrom (gap 18) 2 3 B t) ↔ 6 ∣ t :=
  SixPeriod.least PackRows.densityWide t pos even

theorem onset :
    ∃ B, 17 ≤ B ∧ B ≤ 81 ∧ Profile (gap 18) 2 3 B 6 4 :=
  SixPeriod.locate PackRows.densityWide

theorem exactStart :
    Profile (gap 18) 2 3 25 6 4 ↔ SixPeriod.Early ∧ Endpoint.Last :=
  SixPeriod.onset PackRows.densityWide

/-- 190 of the 228 individual counts are ruled out uniformly. -/
theorem upperFive :
    (AnchorCheck.heights 37).all
      (fun m => BoardCheck.empty 18 3 m (12*m-8) (12*m-4)) = true := by
  apply List.all_eq_true.mpr
  intro m mem
  have h := (AnchorCheck.height 37 m).mp mem
  rw [BoardCheck.empty_iff]
  rintro p lo _ ⟨w,len,real,count⟩
  have := Covered.upper real (by omega)
  omega

theorem thirtyEight :
    AnchorCheck.tests 37 = true ↔ thirteen = true ∧ single 9 23 = true := by
  rw [←original,twenty,Bool.and_eq_true,Covered.reduced]

theorem full :
    FiniteTail.Formulas ↔ Ten.tests = true ∧ thirteen = true ∧ single 9 23 = true := by
  rw [←reduction,twenty,Bool.and_eq_true,Covered.reduced,Ten.exact]

theorem startOf25 (twoTests : Ten.tests = true) (threeTests : thirteen = true) :
    Profile (gap 18) 2 3 25 6 4 :=
  Covered.profile (Ten.second twoTests) threeTests

theorem periods (twoTests : Ten.tests = true) (threeTests : thirteen = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (startOf25 twoTests threeTests).periods B t lo odd pos even

end Strip.Period18
