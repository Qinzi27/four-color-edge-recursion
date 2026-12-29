import Strip.Final18
import Strip.KDenial

/-!
# Results on the original eighteen-column optima
The last two equivalences retain a two-colour test. Neither test is
used for the least period, the interval, or the three-colour formula.
-/
namespace Strip.Verified18
open Grid Concrete

theorem exactThree (m : Nat) (ge : 23 ≤ m) (odd : m%2=1) :
    optimum 18 3 m = 12*m-10 :=
  Final18.exactThree Bridge31.checked m ge odd

theorem all38 : AnchorCheck.tests 37 = true := Final18.tests Bridge31.checked

theorem formulas : FiniteTail.Formulas ↔ SixtyEight.tests = true :=
  (Final18.formulas Bridge31.checked).trans SixtyEight.reduce.symm

theorem onset25 : Profile (gap 18) 2 3 25 6 4 ↔ Final18.Checks :=
  Final18.iff9 Bridge31.checked

theorem results :
    (∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10) ∧
    AnchorCheck.tests 37 = true ∧
    (∀ m, 61 ≤ m → m%2=1 → optimum 18 2 (m+6) = optimum 18 2 m + 68) ∧
    (∀ m, 61 ≤ m → m%2=1 → gap 18 (m+6) = gap 18 m + 4) ∧
    (∀ t, 0 < t → t%2=0 →
      ((∃ B, 3 ≤ B ∧ B%2=1 ∧ PeriodFrom (gap 18) 2 3 B t) ↔ 6 ∣ t)) ∧
    (∃ B, 17 ≤ B ∧ B ≤ 61 ∧ Profile (gap 18) 2 3 B 6 4) ∧
    (FiniteTail.Formulas ↔ SixtyEight.tests = true) ∧
    (Profile (gap 18) 2 3 25 6 4 ↔ Final18.Checks) :=
  ⟨exactThree, all38, Final18.two, Final18.step Bridge31.checked, Period18.least,
    Final18.locate Bridge31.checked, formulas, onset25⟩

end Strip.Verified18
