import Strip.PackRange
import Strip.PackMirror
import Strip.PackNorth

/-!
# Row packing and standard cuts on width eighteen

A single five-row exclusion and its reflection supply the two inequalities
needed by the counting argument. Both intervals below are zero-based.
-/

namespace Strip.PackRows
open Grid CornerGrid PackWindow

private theorem verified : PackBill.Test := by
  intro a b x d e h low
  exact ⟨north _ _ _ _ _ h low,reflect north _ _ _ _ _ h low⟩

/-- Keep five rows at each end for the original cap construction. -/
theorem density (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 31 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T) :
    ∃ S : List Nat, S.Nodup ∧
      (∀ y ∈ S, 5 ≤ y ∧ y+6 ≤ w.length ∧ TwoSmall.Standard T y) ∧
      w.length + 3*countWord w ≤ 34*w.length + 18 + 3*S.length :=
  PackRange.dense verified w T h high odd many K

/-- Keep two rows at each end, the full interval covered by the fee proof. -/
theorem densityWide (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 31 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T) :
    ∃ S : List Nat, S.Nodup ∧
      (∀ y ∈ S, 2 ≤ y ∧ y+3 ≤ w.length ∧ TwoSmall.Standard T y) ∧
      w.length + 3*countWord w ≤ 34*w.length + 12 + 3*S.length :=
  PackRange.wide verified w T h high odd many K

/-- Every internal interval avoiding standard cuts uses one extra fee
per row, up to the two uncharged endpoints of the interval. -/
theorem shortSegment (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 5 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    {a n : Nat} (lo : 2 ≤ a) (hi : a+n+2 ≤ w.length)
    (avoid : ∀ y, a ≤ y → y < a+n → ¬ TwoSmall.Standard T y) :
    n + 3*countWord w ≤ 34*w.length + 8 :=
  PackRange.shortSegment verified w T h high odd many K lo hi avoid

theorem pack : TwoSmall.Pack := PackRange.pay verified

end Strip.PackRows
