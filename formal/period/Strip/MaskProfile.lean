import Strip.MaskUpper
import Strip.Nineteen

/-!
# From the five window exclusions to the sharp period criterion

They settle the six upper tests in one step. The thirteen lower tests
and the two-colour bound are separate inputs.
-/
namespace Strip.MaskCut
open Grid Concrete Widths Upper TwentyChecks MaskWindow

variable (r68 : Reject A 6 8) (r77 : Reject A 7 7)
  (r610 : Reject B 6 10) (r79 : Reject B 7 9) (r88 : Reject B 8 8)

include r68 r77 r610 r79 r88

theorem high : TwentyChecks.six = true :=
  six_iff.mpr fun m big _ => bound r68 r77 r610 r79 r88 m big

theorem profile (second : AnchorMove.Second) (rest : thirteen = true) :
    Profile (gap 18) 2 3 25 6 4 :=
  Nineteen.profile second (by
    rw [nineteen,Bool.and_eq_true]
    exact ⟨high r68 r77 r610 r79 r88,rest⟩)

theorem periods (second : AnchorMove.Second) (rest : thirteen = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (profile r68 r77 r610 r79 r88 second rest).periods B t lo odd pos even

end Strip.MaskCut
