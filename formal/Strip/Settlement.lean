import Strip.DryPay
import Strip.Ends
import Strip.Total
import Strip.Segments
import Strip.Structural

/-!
# A uniform odd-height cost inequality and its width-eighteen application

The uniform argument here treats widths zero or one modulo three. We count
the actual charges directly. No row-account coverage or scan is assumed.
-/

namespace Strip.Settlement

open Grid Prune Cells Cost Band Allocation Widths Affine

variable {n : Nat} {w : Board n} {T : List (Point n)}

theorem middle (hn : 4 ≤ n) (modulus : n%3 ≠ 2) (D : Chart.Data w T) (odd : w.length % 2 = 1)
    {r : Nat} (low : 2 ≤ r) (high : r+2 < w.length) : Pays w T r := by
  by_cases extra : ∃ i, Loose w T (r,i)
  · exact Ends.loose hn extra
  have fill (i : Fin n) : Inside w T (r,i) := by
    by_cases pin : Marked w (r,i)
    · exact Or.inl pin
    apply Or.inr
    exact Classical.byContradiction (fun no =>
      extra ⟨i, ⟨existsCell (by omega) i, pin⟩, no⟩)
  have mid : Mid w r := ⟨by omega, by omega⟩
  by_cases edge : ∃ i j : Fin n, (r,i) ∈ T ∧ (r,j) ∈ T ∧ Near i j
  · exact Segments.pays D mid edge
  by_cases tree : ∃ i, (r,i) ∈ T
  · have sep (i j : Fin n) (ti : (r,i) ∈ T) (ij : Near i j) (tj : (r,j) ∈ T) :
        False := edge ⟨i,j,ti,tj,ij⟩
    exact DryPay.pays hn modulus D ⟨mid,fill,sep,tree⟩ ⟨low,high⟩ odd
  · exact Ends.allPins hn D.core low high
      (fun i => (fill i).resolve_right (fun hit => tree ⟨i,hit⟩))

theorem grouped (hn : 4 ≤ n) (modulus : n%3 ≠ 2)
    (hm : 5 ≤ w.length) (odd : w.length%2 = 1)
    (h : (rect n 2).minimal w) (many : 2 < countWord w)
    {P F : List (Point n)} (L : Incidence.Layout w T P F) :
    2*w.length ≤ Incidence.cost w T P F + 4 := by
  obtain ⟨D⟩ := Chart.obtainData h many L.core
  apply Total.bound L hm
  intro r lo hi
  by_cases top : r = 1
  · subst r
    exact Ends.top hn L.core hm
  by_cases bot : r = w.length-2
  · subst r
    exact Ends.bottom hn L.core hm
  exact middle hn modulus D odd (by omega) (by omega)

/-- No hypothesis on scans, row accounts or witness families. -/
theorem uniform (n m : Nat) (hn : 4 ≤ n) (modulus : n%3 ≠ 2)
    (hm : 5 ≤ m) (odd : m%2 = 1) :
    3*optimum n 2 m ≤ 2*((n-1)*m)+6 := by
  obtain ⟨w, len, h, count⟩ := (optimum_spec n 2 m (by omega) (by decide) (by omega)).1
  by_cases many : 2 < countWord w
  · obtain ⟨T, P, F, L⟩ := Incidence.layout h many
    have eq := Incidence.identity L
    have fee := grouped hn modulus (by omega) (by omega) h many L
    have area : w.length*n = (n-1)*m + m := by
      rw [len, Nat.mul_comm m n]
      have succ : (n-1).succ = n := by omega
      exact (congrArg (fun a => a*m) succ.symm).trans (Nat.succ_mul (n-1) m)
    rw [area] at eq
    omega
  · omega

theorem fifteen (m : Nat) (hm : 5 ≤ m) (odd : m%2 = 1) :
    3*optimum 15 2 m ≤ 28*m+6 := by
  have h := uniform 15 m (by decide) (by decide) hm odd
  omega

theorem charge : Structural.Charge := by
  intro w T P F hm odd h many L
  exact grouped (by decide) (by decide) (by omega) odd h many L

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
