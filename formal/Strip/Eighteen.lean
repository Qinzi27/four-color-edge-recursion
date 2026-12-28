import Strip.Results
import Strip.Settlement

/-!
# Unconditional width-eighteen conclusions for the original optima

Heights here are odd. The period is a positive multiple of six.
The least possible multiplier and the other two residue-class optima
are not determined by this argument.
-/

namespace Strip.Eighteen

open Grid Affine

theorem ceiling (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    3*optimum 18 2 m ≤ 34*m+6 :=
  Settlement.upper m hm odd

theorem exactMultiples (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) (div : m%3 = 0) :
    optimum 18 2 m = 34*(m/3)+2 :=
  Results.exact18 Settlement.charge m hm odd div

theorem twoError (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -56 ≤ residual (heightMax 18 2) 34 3 m ∧
      residual (heightMax 18 2) 34 3 m ≤ 6 :=
  Settlement.twoBounds Lower.inputs m hm odd

theorem twoPeriodic : Tail (residual (heightMax 18 2) 34 3) :=
  Settlement.twoTail Lower.inputs

theorem gapError (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -36 ≤ residual (gap 18) 2 3 m ∧ residual (gap 18) 2 3 m ≤ 53 :=
  Results.bounds18 Settlement.charge m hm odd

theorem gapPeriodic : Tail (residual (gap 18) 2 3) :=
  Results.tail18 Settlement.charge

theorem recurrence :
    ∃ B k : Nat, 3 ≤ B ∧ B % 2 = 1 ∧ 0 < k ∧
      ∀ m : Nat, B ≤ m → m%2 = 1 → gap 18 (m+6*k) = gap 18 m + 4*(k : Int) :=
  Settlement.gain gapPeriodic

end Strip.Eighteen
