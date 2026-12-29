import Strip.LightRows
import Strip.LastStrip

/-!
# Two sharp units in every 22-row interval without a 17-row clean run

A single sharp unit leaves at most one unit of original fee in the
interior 20 rows. A unit flanked by three zeros on both sides is
forbidden. With no seventeen zeros, the maximum length is 2+1+16=19.
-/

namespace Strip.LongLight

open Grid Prune Cells CornerGrid StandardRun Incidence RowLedger

variable {w : Board} {T P F : Sites}

/-- The two adjacent guard rows can be the outer rows of the board. -/
theorem force (L : Layout w T P F) (many : 72 < countWord w)
    (a : Nat) (fit : a+22 ≤ w.length) (few : LightRows.Few w T a 22) :
    ∃ y, 0 < y ∧ y+17 < w.length ∧ StandardRun.Run w T y 17 := by
  have low := LightRows.interior (n := 20) L few
  have present : BandBudget.hasRun (row w T) (a+1) 20 17 := by
    apply Classical.byContradiction
    intro no
    have bound := BandBudget.lengthBound (RowWindow.noOne18 L many)
      (by omega) low (by decide : 3 ≤ 17) no
    omega
  obtain ⟨y,lo,hi,ok⟩ := present
  refine ⟨y,by omega,by omega,by omega,?_⟩
  intro r l u
  have q := ok (r-y) (by omega)
  rwa [Nat.add_sub_of_le l] at q

theorem double (L : Layout w T P F) (many : 72 < countWord w)
    (miss : ¬ ∃ y, 0 < y ∧ y+17 < w.length ∧ StandardRun.Run w T y 17)
    (a : Nat) (lo : 19 ≤ a) (hi : a+22+19 ≤ w.length) :
    ∃ x : Cell 18, a ≤ x.1 ∧ x.1 < a+22 ∧
    ∃ z : Cell 18, a ≤ z.1 ∧ z.1 < a+22 ∧
      2 ≤ TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z) := by
  apply Classical.byContradiction
  intro no
  have margins : 19 ≤ a ∧ a+22 ≤ w.length-19 := ⟨lo, by omega⟩
  apply miss
  apply force L many a (by omega)
  intro x l r z s t
  exact Nat.le_of_not_gt fun e => no ⟨x,l,r,z,s,t,e⟩

end Strip.LongLight
