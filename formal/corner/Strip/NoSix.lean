import Strip.SixCornerGrid
import Strip.SixCornerKernel
import Strip.RimFork
import Strip.BoardCheck

/-!
# An upper bound using the release condition on the rim

Each of four disjoint corners pays six units under the redistributed
charge. This rules out the connected domination count itself.
-/
namespace Strip.NoSix
open Grid CornerGrid RowLedger

variable {w : Board} {T P F : Sites} {m j : Nat}

theorem cost (L : Incidence.Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 16 ≤ w.length) (many : 4 < countWord w) : 23 ≤ total w T :=
  SixCornerGrid.cap SixCorner.sharp L big many (RimFork.both L h big)

theorem upper (pos : 0 < j) (big : 16 ≤ m) :
    optimum 18 j m + 7 ≤ 12*m := by
  obtain ⟨w,len,h,count⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases low : countWord w ≤ 4
  · omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have a := cost L h (by omega) (by omega)
  have b := RowLedger.identity L
  omega

theorem top (pos : 0 < j) (big : 16 ≤ m) :
    BoardCheck.empty 18 j m (12*m-6) (12*m-4) = true := by
  rw [BoardCheck.empty_iff]
  intro p l _ real
  have a := upper pos big
  have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
  omega

theorem truncate (pos : 0 < j) (big : 16 ≤ m) (lo hi : Nat) :
    BoardCheck.empty 18 j m lo (min (12*m-7) hi) = true ↔
      BoardCheck.empty 18 j m lo hi = true := by
  rw [BoardCheck.empty_iff,BoardCheck.empty_iff]
  constructor
  · intro h p l u real
    have b := (optimum_spec 18 j m (by decide) pos (by omega)).2 _ real
    have a := upper pos big
    exact h p l (by omega) real
  · intro h p l u
    exact h p l (by omega)

end Strip.NoSix
