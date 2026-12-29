import Strip.EndLedger

/-!
# The four-corner bound before accounting for a central crossing
-/
namespace Strip.SixCap
open Grid RowLedger EndLedger CornerGrid
variable {w : Board} {T P F : Sites}

/-- Both orientations of the forbidden boundary pattern follow from
single releases on the same original board. -/
theorem cost (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (high : 23 ≤ w.length) (many : 72 < countWord w) : 22 ≤ total w T := by
  have a := endLower L h high many false
  have b := endLower L h high many true
  have c := budget L
  have d := splitRows _ high (remaining w T P F)
  omega

/-- At least twenty-two units imply at least twenty-three by congruence
in the identity 3p + C = 36m + 2. Thus p is at most 12m minus seven. -/
theorem upper (m : Nat) (high : 23 ≤ m) :
    optimum 18 3 m + 7 ≤ 12*m := by
  obtain ⟨w,len,h,num⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  by_cases many : 72 < countWord w
  · obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
    have a := cost L h (by omega) many
    have b := RowLedger.identity L
    omega
  · omega

end Strip.SixCap
