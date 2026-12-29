import Strip.ShortTables
import Strip.ShortLift

/-!
# A certified shortening of every fifteen-row coloured word

Fourteen transitions become twelve. The certificate covers all side
differences strictly inside the two extreme cases after normalization.
ShortSplit treats tight sides separately and splits off stationary
columns. Consequently both directions of the variation test hold.
-/
namespace Strip.ShortWord

set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- Exhaust the required phase and displacement cases by kernel reduction. -/
theorem verified : ShortBounds.all ShortTables.book = true := by
  decide +kernel

theorem contract : ShortSplit.Core :=
  ShortBounds.core ShortTables.book verified

theorem shorten {α : Fin 4} {p : ChainPanel.Phase} {X : ChainPanel.Panel}
    (h : ChainPanel.Valid α p X 14) :
    ∃ Y, ChainPanel.Valid α p Y 12 ∧ ChainPanel.Equivalent X Y 14 12 :=
  ShortLift.transport (ShortSplit.assemble contract) h

/-- Two valid entries, followed by five deliberate faults. We corrupt a
bounding surface, a separation witness, the endpoint paths, one split
branch and finally the entire table. -/
theorem controls :
    let a := ((ShortTables.book.getD 0 []).getD 0 []).getD 0 default
    let d := ((ShortTables.book.getD 2 []).getD 0 []).getD 3 default
    let first := ShortBounds.checked (ShortBounds.bits 0) 2 (-1)
    let split := ShortBounds.checked (ShortBounds.bits 0) 4 0
    first a = true ∧ split d = true ∧
    first {a with yes := {a.yes with high := a.yes.high + 1}} = false ∧
    first {a with yes := {a.yes with times := 0}} = false ∧
    first {a with yes := {a.yes with trails := 0}} = false ∧
    split {d with no := default} = false ∧
    ShortBounds.all [] = false := by
  decide +kernel

end Strip.ShortWord
