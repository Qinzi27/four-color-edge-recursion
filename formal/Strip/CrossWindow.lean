import Strip.CrossCount
import Strip.CrossBool
import Strip.CrossLeft
import Strip.CrossRight

/-!
# Fourteen payments in eleven rows

Each disjoint corner already accounts for six. If only thirteen units
are available, the single remaining unit can go to the west corner,
the east corner or the complement. The central tree edge excludes
all three alternatives by the local window lemmas.
-/
namespace Strip.CrossWindow
open CornerCost SixWindow ForkWindow

private theorem joint (l r m t : Nat) (hl : 6 ≤ l) (hr : 6 ≤ r)
    (s : l + r + m = t) (balance : 7 ≤ l ∨ 7 ≤ r ∨ 2 ≤ m)
    (left : 8 ≤ l ∨ 7 ≤ r ∨ 1 ≤ m) (right : 7 ≤ l ∨ 8 ≤ r ∨ 1 ≤ m) :
    14 ≤ t := by omega

theorem bound (x : Bits) (f : Point → Nat) (h : Local x f) : 14 ≤ (points.map f).sum := by
  have d := convert h
  have W := count f west
  have E := count f east
  have M := CornerGrid.credit f middle
  refine joint _ _ _ _ h.westPay h.eastPay (sum f) ?_ ?_ ?_
  · rcases balanced x _ _ d with a|b|c
    · exact .inl (W.2.2.2.1 a)
    · exact .inr (.inl (E.2.2.2.1 b))
    · exact .inr (.inr (M.2.1 c))
  · rcases leftHeavy x _ _ d with a|b|c
    · exact .inl (W.2.2.2.2 a)
    · exact .inr (.inl (E.2.2.2.1 b))
    · exact .inr (.inr (M.1 c))
  · rcases rightHeavy x _ _ d with a|b|c
    · exact .inl (W.2.2.2.1 a)
    · exact .inr (.inl (E.2.2.2.2 b))
    · exact .inr (.inr (M.1 c))

end Strip.CrossWindow
