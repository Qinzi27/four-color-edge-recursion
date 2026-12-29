import Strip.PropTrace
import Strip.PackLowCost

/-!
# A two-unit row needs two half units from its neighbours

A four-unit neighbour gives one half, and a five-unit neighbour gives
both halves. An empty outer buffer cannot be omitted, since its incident
edge labels constrain the three counted rows.
-/
namespace Strip.PackWindow
open PackLowCost

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def admissible (a b y w z : Row) :=
  line a ∧ line b ∧ line y ∧ line w ∧ line z ∧
    stack a b ∧ stack b y ∧ stack y w ∧ stack w z ∧ top a ∧ bot z ∧
    localRow a b y ∧ localRow b y w ∧ localRow y w z ∧ anyC (X y)

open PackTile

/-- Use the existing fifteen-column normalizer. Exactly three more cells
stand for the remaining columns of the same physical row. -/
def full (a b : Fin 15 → CellCode) : Row :=
  fun i => if h : i.val < 15 then a ⟨i.val,h⟩ else b ⟨i.val-15,by omega⟩

def first (a : Row) : Fin 15 → CellCode := fun i => a ⟨i.val,by omega⟩
def last (a : Row) : Fin 15 → CellCode :=
  fun i => a ⟨min 17 (i.val+15),by omega⟩

theorem unpack (a : Row) : full (first a) (last a) = a := by
  funext i
  unfold full
  split
  · rfl
  · unfold last
    congr 1
    apply Fin.ext
    simp only
    omega

end Strip.PackWindow
