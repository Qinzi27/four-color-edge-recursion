import Strip.Start18
import Strip.SeventyThree
import Strip.WholeProjection

/-!
# Single entry point for the transitive dependency audit

Unconditional statements appear first. The classification *at 25* is
an equivalence to the nineteen comparisons or a consequence of the
two separate sets of finite board checks.
-/
namespace Strip.Review
open Grid Concrete TwentyChecks

theorem sharp :
    FiniteTail.Formulas ↔ SeventyThree.tests = true ∧ thirteen = true ∧ single 9 23 = true := by
  rw [Period18.full,SeventyThree.reduce]

theorem classified (two : SeventyThree.tests = true) (three : thirteen = true) :
    Profile (gap 18) 2 3 25 6 4 :=
  Period18.startOf25 (SeventyThree.reduce.mp two) three

theorem fromProjection (two : SeventyThree.tests = true)
    (stop : ∀ m ∈ low, ¬ WholeProjection.Feasible m) :
    Profile (gap 18) 2 3 25 6 4 :=
  classified two (WholeProjection.thirteenOf stop)

theorem results :
    (∀ m, 23 ≤ m → optimum 18 3 m + 9 ≤ 12*m) ∧
    (∀ m, 79 ≤ m → m%2=1 → optimum 18 2 (m+6) = optimum 18 2 m + 68) ∧
    (∀ m, 81 ≤ m → m%2=1 → gap 18 (m+6) = gap 18 m + 4) ∧
    (∀ t, 0 < t → t%2=0 →
      ((∃ B, 3 ≤ B ∧ B%2=1 ∧ PeriodFrom (gap 18) 2 3 B t) ↔ 6 ∣ t)) ∧
    (∃ B, 17 ≤ B ∧ B ≤ 81 ∧ Profile (gap 18) 2 3 B 6 4) ∧
    (AnchorCheck.heights 37).all
      (fun m => BoardCheck.empty 18 3 m (12*m-8) (12*m-4)) = true ∧
    (AnchorCheck.tests 37 = true ↔ thirteen = true ∧ single 9 23 = true) ∧
    (FiniteTail.Formulas ↔ SeventyThree.tests = true ∧ thirteen = true ∧ single 9 23 = true) ∧
    (Profile (gap 18) 2 3 25 6 4 ↔ Start18.Checks) ∧
    (SeventyThree.tests = true → thirteen = true → Profile (gap 18) 2 3 25 6 4) :=
  ⟨Covered.bound, Period18.two, Period18.step, Period18.least, Period18.onset,
   Period18.upperFive, Period18.thirtyEight, sharp, Start18.iff19, classified⟩

end Strip.Review
