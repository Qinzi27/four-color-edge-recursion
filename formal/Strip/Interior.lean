import Strip.Window
import Strip.LowCost
import Strip.Settlement
import Strip.Sieve

/-!
# Payment by a crossing middle row

The row already has two tokens. If the actual count does not reach
three, its propositional cost is low. Looking at one additional row
above and below then forces an ordinary five-token offer or a flagged
offer from one of the two neighbours.
-/

namespace Strip.Interior

open Grid Prune Cells Band Allocation Tile Window

variable {w : Board 15} {T P F : List (Point 15)}

/-- In the outer check the extra row may meet the horizontal frame.
The two boundary conditions are treated separately on each side. -/
theorem paid (L : Incidence.Layout w T P F) (D : Chart.Data w T) {y : Nat}
    (lo : 2 ≤ y) (hi : y+2 < w.length) (odd : w.length % 2 = 1)
    (above : ∃ a, (y-1,a) ∈ T) (below : ∃ b, (y+1,b) ∈ T) :
    3 ≤ Transfers.rows w T P F y ∨ (Transfers.rows w T P F y = 2 ∧
      (Transfers.Offer (Transfers.rows w T P F) (Transfers.Flag w T) y (y-1) ∨
       Transfers.Offer (Transfers.rows w T P F) (Transfers.Flag w T) y (y+1))) := by
  by_cases plenty : 3 ≤ Transfers.rows w T P F y
  · exact Or.inl plenty
  have lower := Transfers.crossed L lo hi above below
    (Settlement.middle (by decide) D odd lo hi)
  have two : Transfers.rows w T P F y = 2 := by omega
  refine Or.inr ⟨two, ?_⟩
  have mid := Window.fromBoard L D lo hi odd above below
  have low := LowCost.low L D lo hi (Nat.le_of_eq two)
  have highPair := Window.stack_of D (y-2) (by omega)
  rw [show y-2+1 = y-1 by omega] at highPair
  have highEnd : top (code D (y-2)) ∨ rimN (code D (y-2)) := by
    by_cases edge : y-2 = 0
    · exact Or.inr (Window.rimN_of D (y-2) (by omega) edge)
    · exact Or.inl (Window.top_of D (y-2) ⟨by omega,by omega⟩)
  have lowEnd : bot (code D (y+2)) ∨ rimS (code D (y+2)) := by
    by_cases edge : y+2+1 = w.length
    · exact Or.inr (Window.rimS_of D (y+2) edge)
    · exact Or.inl (Window.bot_of D (y+2) ⟨by omega,by omega⟩)
  have offers := Sieve.offer (code D (y-2)) (code D (y-1)) (code D y)
    (code D (y+1)) (code D (y+2)) mid low
    (Window.line_of D (y-2) (by omega)) highPair highEnd
    (Window.line_of D (y+2) hi) (Window.stack_of D (y+1) hi) lowEnd
  rcases offers with h | h | h | h
  · exact Or.inl (Or.inl (Donors.five L (Window.runN_of D lo hi h)))
  · exact Or.inr (Or.inl (Donors.five L (Window.runS_of D lo hi h)))
  · have step : Next y (y-1) := Or.inr (by omega)
    have flag := Donors.flag L step (Window.side_of D (by omega) (by omega) h)
    exact Or.inl (Or.inr ⟨Transfers.flagFour L flag,flag⟩)
  · have step : Next y (y+1) := Or.inl rfl
    have flag := Donors.flag L step (Window.side_of D (by omega) (by omega) h)
    exact Or.inr (Or.inr ⟨Transfers.flagFour L flag,flag⟩)

end Strip.Interior
