import Strip.RimTenGrid
import Strip.RimTenKernel
import Strip.EndAngles
import Strip.BoardCheck

/-!
# A direct grid proof of the connected-domination bound at width 18

A charge at most 17 forces six centres on a single end row. The
horizontal neighbours on that row, the angles and the opposite corners
cost at least 18. Integrality increases the bound to 20.
-/
namespace Strip.NoFive
open Grid CornerGrid RowLedger
set_option maxHeartbeats 2000000

variable {w : Board} {T P F : Sites} {m j : Nat}

theorem cost (L : Incidence.Layout w T P F) (big : 20 ≤ w.length) :
    20 ≤ total w T := by
  have id := RowLedger.identity L
  by_cases h : total w T ≤ 17
  · obtain ⟨v,hit⟩ := RimTen.edge RimTen.sharp L big (by omega) h
    have low := EndAngles.cost L hit (RimTen.extra L big v)
    omega
  · omega

theorem upper (pos : 0 < j) (big : 20 ≤ m) :
    optimum 18 j m + 6 ≤ 12*m := by
  obtain ⟨w,len,h,count⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases low : countWord w ≤ 2
  · omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have a := cost L (by omega)
  have b := RowLedger.identity L
  omega

theorem top (pos : 0 < j) (big : 20 ≤ m) :
    BoardCheck.empty 18 j m (12*m-5) (12*m-4) = true := by
  rw [BoardCheck.empty_iff]
  intro p l _ real
  have a := upper pos big
  have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
  omega

theorem truncate (pos : 0 < j) (big : 20 ≤ m) (lo hi : Nat) :
    BoardCheck.empty 18 j m lo (min (12*m-6) hi) = true ↔
      BoardCheck.empty 18 j m lo hi = true := by
  rw [BoardCheck.empty_iff,BoardCheck.empty_iff]
  constructor
  · intro h p l u real
    have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
    have a := upper pos big
    exact h p l (by omega) real
  · intro h p l u
    exact h p l (by omega)

end Strip.NoFive
