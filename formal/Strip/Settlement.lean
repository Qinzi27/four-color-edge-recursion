import Strip.DryPay
import Strip.Ends
import Strip.Total
import Strip.Segments
import Strip.Structural

/-!
# The width-eighteen cost inequality on arbitrary minimal boards

Only the original two-colour budget and odd height are needed. We count
the actual charges directly. No row-account coverage or scan is assumed.
-/

namespace Strip.Settlement

open Grid Prune Cells Cost Band Allocation Widths Affine

variable {w : Board} {T : List Point}

theorem middle (D : Chart.Data w T) (odd : w.length % 2 = 1)
    {r : Nat} (low : 2 ≤ r) (high : r+2 < w.length) : Pays w T r := by
  by_cases extra : ∃ i, Loose w T (r,i)
  · exact Ends.loose extra
  have fill (i : Fin 18) : Inside w T (r,i) := by
    by_cases pin : Marked w (r,i)
    · exact Or.inl pin
    apply Or.inr
    exact Classical.byContradiction (fun no =>
      extra ⟨i, ⟨existsCell (by omega) i, pin⟩, no⟩)
  have mid : Mid w r := ⟨by omega, by omega⟩
  by_cases edge : ∃ i j : Fin 18, (r,i) ∈ T ∧ (r,j) ∈ T ∧ Near i j
  · exact Segments.pays D mid edge
  by_cases tree : ∃ i, (r,i) ∈ T
  · have sep (i j : Fin 18) (ti : (r,i) ∈ T) (ij : Near i j) (tj : (r,j) ∈ T) :
        False := edge ⟨i,j,ti,tj,ij⟩
    exact DryPay.pays D ⟨mid,fill,sep,tree⟩ ⟨low,high⟩ odd
  · exact Ends.allPins D.core low high
      (fun i => (fill i).resolve_right (fun hit => tree ⟨i,hit⟩))

theorem charge : Structural.Charge := by
  intro w T P F hm odd h many L
  obtain ⟨D⟩ := Chart.obtainData h many L.core
  apply Total.bound L hm
  intro r lo hi
  by_cases top : r = 1
  · subst r
    exact Ends.top L.core hm
  by_cases bot : r = w.length-2
  · subst r
    exact Ends.bottom L.core hm
  exact middle D odd (by omega) (by omega)

theorem upper (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    3*optimum 18 2 m ≤ 34*m+6 :=
  Structural.charge_iff.mp charge m hm odd

theorem twoBounds (data : Inputs) (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -56 ≤ residual (heightMax 18 2) 34 3 m ∧
      residual (heightMax 18 2) 34 3 m ≤ 6 := by
  have hi := upper m hm odd
  have low := (lower18 data m (by omega) odd).1
  rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega)] at low
  unfold residual heightMax
  split at low <;> omega

theorem twoTail (data : Inputs) : Tail (residual (heightMax 18 2) 34 3) := by
  obtain ⟨B,L,pos,even,st⟩ := eventual_affine 18 2 (by decide) (by decide)
  have stable := residual_stable st 34 3
  have late : Stable (residual (heightMax 18 2) 34 3) (max B 7) L :=
    fun m hm => stable m (by omega)
  apply tail_of_period (B := max B 7) pos even
  apply stable_bounded_odd late even 56
  intro m hm odd
  obtain ⟨lo,hi⟩ := twoBounds data m (by omega) odd
  omega

/-- Recover an actual eventual recurrence without claiming a period
of six. The period supplied by the kernel has the form six times k. -/
theorem gain (tail : Tail (residual (gap 18) 2 3)) :
    ∃ B k : Nat, 3 ≤ B ∧ B % 2 = 1 ∧ 0 < k ∧
      ∀ m : Nat, B ≤ m → m%2 = 1 → gap 18 (m+6*k) = gap 18 m + 4*(k : Int) := by
  obtain ⟨B,P,lo,odd,pos,even,all⟩ := tail
  have h := (all B P lo odd pos even).mpr ⟨Nat.le_refl _, Nat.dvd_refl _⟩
  obtain ⟨k, eq⟩ := Combining.dvd18 B P even h
  subst P
  refine ⟨B,k,lo,odd,by omega,?_⟩
  intro m hm om
  have step := h m hm om
  unfold residual at step
  omega

end Strip.Settlement
