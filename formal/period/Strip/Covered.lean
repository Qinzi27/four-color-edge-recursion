import Strip.MaskProfile
import Strip.RejectA68
import Strip.RejectA77
import Strip.RejectB610
import Strip.RejectB79
import Strip.RejectB88
import Strip.CapClose

/-!
# Width eighteen, unconditional upper count

Every rejection is a theorem about the very same reflected mask as the
one projected by MaskUpper. No enumeration or coverage premise is used.
-/
namespace Strip.Covered
open Grid MaskCut Concrete TwentyChecks

theorem upper {w : CornerGrid.Board} (real : (rect 18 3).minimal w) (big : 23 ≤ w.length) :
    countWord w + 9 ≤ 12*w.length :=
  MaskCut.upper rejectA68 rejectA77 rejectB610 rejectB79 rejectB88 real big

theorem bound (m : Nat) (ge : 23 ≤ m) : optimum 18 3 m + 9 ≤ 12*m :=
  MaskCut.bound rejectA68 rejectA77 rejectB610 rejectB79 rejectB88 m ge

theorem high : six = true :=
  MaskCut.high rejectA68 rejectA77 rejectB610 rejectB79 rejectB88

theorem reduced : nineteen = true ↔ thirteen = true := by
  simp only [nineteen,high,Bool.true_and]

theorem profile (two : AnchorMove.Second) (rest : thirteen = true) :
    Profile (gap 18) 2 3 25 6 4 :=
  Nineteen.profile two (reduced.mpr rest)

theorem periods (pay : TwoSmall.Pack) (checked : PackOptimal.tests = true)
    (rest : thirteen = true) (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1)
    (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (profile (PackOptimal.second CapRows.reclose pay checked) rest).periods B t lo odd pos even

theorem sharp23 : 266 ≤ optimum 18 3 23 ∧ optimum 18 3 23 ≤ 267 := by
  have l := (Lower.all18 23 (by decide) (by decide)).2
  have u := bound 23 (by decide)
  change 266 ≤ optimum 18 3 23 at l
  omega

end Strip.Covered
