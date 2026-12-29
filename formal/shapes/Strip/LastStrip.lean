import Strip.QuietRows
import Strip.FreeRows
import Strip.MiddleCharge
import Strip.FortyThree

/-!
# Restricting a last failure by the charge in the middle

All geometrical assertions are about the actual tree, with both accounts
on it. A zero in one account need not be a zero in the other. The proof
uses a margin of one row on each side when changing accounts.
-/
namespace Strip.LastStrip
open Grid Prune Cells CornerGrid StandardRun Incidence RowLedger
  CapEndCost EndPatterns AnchorCheck ColourRun
set_option maxHeartbeats 2500000
variable {w : Board} {T P F : Sites}

def Absent (w : Board) (T : Sites) :=
  ¬ ∃ y, 0 < y ∧ y+8 < w.length ∧ Run w T y 8

theorem costly (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w)
    (miss : Absent w T) (v : Bool) : 14 ≤ cost w T v := by
  apply Nat.le_of_not_gt
  intro small
  have calm := quiet13 L h big many v (by omega)
  have pattern := QuietRows.straight L big calm
  apply miss
  let y := if v then w.length-10 else 1
  have size : 0 < y ∧ y+8 < w.length := by unfold y; split <;> omega
  refine ⟨y,size.1,size.2,by omega,?_⟩
  intro r lo hi
  apply FreeRows.vertical L (by omega) (by omega)
  intro s l u c
  let i := if v then w.length-s else s+1
  have range : 1 ≤ i ∧ i ≤ 11 ∧ yAt w.length v i = s := by
    cases v <;> simp [i,y,yAt] at lo hi ⊢ <;> omega
  exact range.2.2 ▸ pattern i range.1 range.2.1 c

theorem interior (L : Layout w T P F) (miss : Absent w T)
    (a : Nat) (lo : 11 ≤ a) (hi : a+10+11 ≤ w.length) :
    ∃ r, a ≤ r ∧ r < a+10 ∧ ∃ c : Fin 18, 0 < TurnFee.sharp w T (r,c) := by
  apply Classical.byContradiction
  intro no
  apply miss
  refine ⟨a+1,by omega,by omega,by omega,?_⟩
  intro r l u
  apply FreeRows.zero L (by omega) (by omega)
  intro s p q c
  exact Nat.eq_zero_of_not_pos fun paid => no ⟨s,by omega,by omega,c,paid⟩

theorem endOnly (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (miss : Absent w T) (eq : total w T = 26) :
    w.length < 32 ∧ cost w T false = 14 ∧ cost w T true = 14 ∧
    ∃ v, ¬few w T v := by
  have id := RowLedger.identity L
  have top := costly L h big (by omega) miss false
  have bot := costly L h big (by omega) miss true
  have b := totalCap L big
  refine ⟨?_,by omega,by omega,?_⟩
  · by_cases high : 32 ≤ w.length
    · have paid := MiddleCharge.many L big 1 (by omega) (interior L miss)
      omega
    · omega
  · obtain ⟨v,bad⟩ := alternatives L h big (by omega)
    have t : cost w T v = 14 := by cases v <;> omega
    rcases bad with ⟨_,_⟩|⟨_,no⟩|⟨_,_⟩
    · omega
    · exact ⟨v,no⟩
    · omega

end Strip.LastStrip
