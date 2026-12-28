import Strip.Incidence
import Strip.Matching
import Strip.Combining

/-!
# The exact remaining geometric inequality

This reduction quantifies over actual critical layouts. It has both
directions, so neither slack nor an extra existence condition is hidden.
-/

namespace Strip.Structural

open Grid Prune

def Charge : Prop :=
  ∀ (w : List (Pins 18)) (T P F : List (Cell 18)),
    7 ≤ w.length → w.length % 2 = 1 → (rect 18 2).minimal w →
    2 < countWord w → Incidence.Layout w T P F →
    2*w.length ≤ Incidence.cost w T P F + 4

theorem charge_iff : Charge ↔
    ∀ m : Nat, 7 ≤ m → m % 2 = 1 → 3*optimum 18 2 m ≤ 34*m + 6 := by
  constructor
  · intro charge m hm odd
    obtain ⟨w, len, h, count⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
    by_cases many : 2 < countWord w
    · obtain ⟨T, P, F, L⟩ := Incidence.layout h many
      have eq := Incidence.identity L
      have fee := charge w T P F (by omega) (by omega) h many L
      omega
    · omega
  · intro bound w T P F hm odd h _ L
    have hit := (optimum_spec 18 2 w.length (by decide) (by decide) (by omega)).2
      (countWord w) ⟨w, rfl, h, rfl⟩
    have eq := Incidence.identity L
    have high := bound w.length hm odd
    omega

theorem fromLedger (h : Ledger.Coverage) : Charge :=
  charge_iff.mpr (Ledger.upper18 h)

theorem strips (m j : Nat) (hm : 4 ≤ m) (hj : 0 < j) :
    optimum 15 j m + 1 ≤ 10*m ∧ optimum 18 j m + 1 ≤ 12*m := by
  have a := Incidence.upper 15 j m (by decide) hj hm
  have b := Incidence.upper 18 j m (by decide) hj hm
  omega

end Strip.Structural
