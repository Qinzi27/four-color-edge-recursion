import Strip.CrossGrid
import Strip.CrossWindow

/-!
# Excluding the fourth excess weight

The degree budget and the four disjoint corners permit at most
thirteen units in the crossing window of an alleged violation.
The reconstructed local proof needs at least fourteen.
-/
namespace Strip.CrossCap
open Grid CornerGrid RowLedger

theorem cost {w : Board} {T P F : Sites} (L : Incidence.Layout w T P F)
    (h : (rect 18 3).minimal w) (big : 23 ≤ w.length) (many : 72 < countWord w) :
    24 ≤ total w T := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨v,ok,small⟩ := CrossGrid.cheapWindow L h big many (by omega)
  have large := CrossWindow.bound _ _ ok
  omega

/-- A fee at least twenty-four is at least twenty-six by congruence.
The board therefore has at most 12m minus eight prescribed cells. -/
theorem upper (m : Nat) (high : 23 ≤ m) :
    optimum 18 3 m + 8 ≤ 12*m := by
  obtain ⟨w,len,h,num⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  by_cases many : 72 < countWord w
  · obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
    have a := cost L h (by omega) many
    have b := RowLedger.identity L
    omega
  · omega

end Strip.CrossCap
