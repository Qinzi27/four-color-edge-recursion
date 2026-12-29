import Strip.EndStraight
import Strip.SevenCornerKernel
import Strip.SevenCornerGrid
import Strip.BoardCheck

/-!
# Exclude all counts above 12m-8

The low-cost end equations force both outer rows to contain the six
centres. Any critical tree meeting these centres must connect distinct
columns. Its horizontal endpoints account for the final two units.
-/
namespace Strip.NoSeven
open Grid CornerGrid RowLedger ColourRun

variable {w : Board} {T P F : Sites} {m j : Nat}

theorem cost (L : Incidence.Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) : 26 ≤ total w T := by
  have id := RowLedger.identity L
  by_cases small : total w T ≤ 23
  · have ends := SevenCornerGrid.atEnd SevenCorner.low SevenCorner.edge SevenCorner.align
      L h big many small
    exact EndStraight.cost L big ends
  · omega

theorem upper (pos : 0 < j) (big : 23 ≤ m) :
    optimum 18 j m + 8 ≤ 12*m := by
  obtain ⟨w,len,h,count⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases low : countWord w ≤ 4
  · omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have a := cost L h (by omega) (by omega)
  have b := RowLedger.identity L
  omega

theorem top (pos : 0 < j) (big : 23 ≤ m) :
    BoardCheck.empty 18 j m (12*m-7) (12*m-4) = true := by
  rw [BoardCheck.empty_iff]
  intro p l _ real
  have a := upper pos big
  have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
  omega

theorem truncate (pos : 0 < j) (big : 23 ≤ m) (lo hi : Nat) :
    BoardCheck.empty 18 j m lo (min (12*m-8) hi) = true ↔
      BoardCheck.empty 18 j m lo hi = true := by
  rw [BoardCheck.empty_iff,BoardCheck.empty_iff]
  constructor
  · intro h p l u real
    have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
    have a := upper pos big
    exact h p l (by omega) real
  · intro h p l u
    exact h p l (by omega)

end Strip.NoSeven
