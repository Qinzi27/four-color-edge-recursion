import Strip.LightRows
import Strip.LastStrip

/-!
# A last excess of one has height at most 47

If a thirteen-row interior interval uses at most one sharp unit,
its inner eleven rows pay at most one original unit. The certified
word bound would then give 22 ≤ 7 + 14, which is impossible.
-/
namespace Strip.SharpMiddle
open Grid Prune Cells CornerGrid StandardRun Incidence RowLedger
  CapEndCost EndPatterns AnchorCheck ColourRun LastStrip
set_option maxHeartbeats 2800000
variable {w : Board} {T P F : Sites}

theorem double (L : Layout w T P F) (big : 23 ≤ w.length) (many : 72 < countWord w)
    (miss : Absent w T) (a : Nat) (lo : 11 ≤ a) (hi : a+13+11 ≤ w.length) :
    ∃ x : Cell 18, a ≤ x.1 ∧ x.1 < a+13 ∧
    ∃ z : Cell 18, a ≤ z.1 ∧ z.1 < a+13 ∧
      2 ≤ TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z) := by
  apply Classical.byContradiction
  intro no
  have low := LightRows.cheap L big lo hi (by
    intro x l r z s t
    exact Nat.le_of_not_gt fun e => no ⟨x,l,r,z,s,t,e⟩)
  let b := w.length-(a+12)
  have bound := WordBound.lengthBound WordBound.ok8 (p := 14) (a:=a+1) (b:=b)
    (by decide) (by decide) (FeeGrid.safe L many) (by omega) (by unfold b; omega)
    (by unfold b; omega) (by
      rintro ⟨y,l,r,zz⟩
      unfold b at r
      refine miss ⟨y,by omega,by omega,by omega,?_⟩
      intro s u v
      have q := zz (s-y) (by omega)
      rwa [Nat.add_sub_of_le u] at q)
  rw [show w.length-(a+1)-b = 11 by unfold b; omega] at bound
  change 2*11 ≤ 7*BandBudget.tally (row w T) (a+1) 11 + 14 at bound
  omega

theorem short (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (over : 12*w.length < countWord w+10)
    (miss : Absent w T) : w.length < 48 := by
  apply Nat.lt_of_not_ge
  intro long
  have id := RowLedger.identity L
  have top := costly L h big (by omega) miss false
  have bot := costly L h big (by omega) miss true
  have mid := MiddleCharge.two L long (double L big (by omega) miss)
  omega

end Strip.SharpMiddle
