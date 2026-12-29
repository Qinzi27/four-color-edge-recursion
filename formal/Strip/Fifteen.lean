import Strip.PairEnd
import Strip.Settlement
import Strip.Results
import Strip.Interior

/-!
# Width fifteen on odd heights

The end pairs retain four units each. Every internal row retains three
after simultaneous transfers. The local argument concerns genuine
critical layouts, so the ceiling applies to the original grid optimum.
The gap grows by its period on an odd-height tail. No particular onset
or period length is asserted here.
-/

namespace Strip.Fifteen

open Grid Widths Affine Allocation

variable {w : Board 15} {T P F : List (Point 15)}

/-- Each end pair accounts for four units. The two types of incoming
requests are compatible even when one donor supplies both neighbours. -/
theorem grouped (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    (hm : 7 ≤ w.length) (odd : w.length % 2 = 1) :
    3*w.length ≤ Incidence.cost w T P F + 4 := by
  obtain ⟨first,top⟩ := PairEnd.endPair L D (r := 0) (s := 1) (.inl ⟨rfl,rfl⟩) hm
  obtain ⟨last,bottom⟩ := PairEnd.endPair L D (r := w.length-1) (s := w.length-2)
    (.inr ⟨by omega,by omega⟩) hm
  apply Transfers.bound L hm (flag := Transfers.Flag w T)
  refine ⟨first,last,top,by omega,?_,?_⟩
  · intro y lo hi
    by_cases hit : (∃ a, (y-1,a) ∈ T) ∧ ∃ b, (y+1,b) ∈ T
    · rcases Interior.paid L D lo hi odd hit.1 hit.2 with enough | request
      · exact .inl enough
      · exact .inr (.inl request)
    · exact .inr (.inr (Transfers.rescue L (by decide) lo hi hit))
  · intro j _ _ left right
    exact Transfers.flagFive L (by omega) left right

/-- In the identity C + 3p = 30m + 2, the bound C ≥ 3m - 4 gives
3p ≤ 27m + 6. A conflict of size at most two needs no tree. -/
theorem ceiling (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    optimum 15 2 m ≤ 9*m+2 := by
  obtain ⟨a, len, h, count⟩ := (optimum_spec 15 2 m (by decide) (by decide) (by omega)).1
  by_cases many : 2 < countWord a
  · obtain ⟨T, P, F, L⟩ := Incidence.layout h many
    obtain ⟨D⟩ := Chart.obtainData h many L.core
    have cost := grouped L D (by omega) (by omega)
    have eq := Incidence.identity L
    omega
  · omega

theorem twoError (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -7 + (extra15 m : Int) ≤ residual (heightMax 15 2) 9 1 m ∧
      residual (heightMax 15 2) 9 1 m ≤ 2 := by
  have upper := ceiling m hm odd
  have lower := (Lower.all15 m (by omega) odd).1
  rw [two15,if_neg (show m ≠ 3 by omega),if_neg (show m ≠ 5 by omega)] at lower
  unfold residual heightMax
  omega

theorem twoPeriodic : Tail (residual (heightMax 15 2) 9 1) := by
  obtain ⟨B,L,pos,even,st⟩ := eventual_affine 15 2 (by decide) (by decide)
  have stable := residual_stable st 9 1
  have late : Stable (residual (heightMax 15 2) 9 1) (max B 7) L :=
    fun m hm => stable m (by omega)
  apply tail_of_period (B := max B 7) pos even
  apply stable_bounded_odd late even 7
  intro m hm odd
  obtain ⟨lo,hi⟩ := twoError m (by omega) odd
  omega

theorem threeError (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -8 + (if m = 9 then 2 else 0) ≤ residual (heightMax 15 3) 10 1 m ∧
      residual (heightMax 15 3) 10 1 m ≤ -1 := by
  have upper := (Structural.strips m 3 (by omega) (by decide)).1
  have lower := (Lower.all15 m (by omega) odd).2
  rw [three15,if_neg (show m ≠ 3 by omega),if_neg (show m ≠ 5 by omega)] at lower
  unfold residual heightMax
  by_cases e : m = 9
  · rw [if_pos e] at lower ⊢
    omega
  · rw [if_neg e] at lower ⊢
    omega

theorem threePeriodic : Tail (residual (heightMax 15 3) 10 1) :=
  (Lower.rate15 3 (by decide)).2.2

/-- The two finite-height corrections survive subtraction. -/
theorem gapError (m : Nat) (hm : 7 ≤ m) (odd : m%2 = 1) :
    -10 + (if m = 9 then 2 else 0) ≤ residual (gap 15) 1 1 m ∧
      residual (gap 15) 1 1 m ≤ 6 - (extra15 m : Int) := by
  have high := (twoError m hm odd).2
  have low := (threeError m hm odd).1
  refine ⟨?_, Results.upper15 m hm odd⟩
  unfold residual at low high ⊢
  unfold gap
  omega

theorem gapPeriodic : Tail (residual (gap 15) 1 1) := by
  apply Lower.criterion15.mpr
  exact ⟨2,fun m hm odd => (twoError m hm odd).2⟩

/-- Sublinear errors, using all positive integer reciprocal tolerances.
The respective odd-height slopes are nine, ten and one. -/
theorem rates :
    SmallOdd (residual (heightMax 15 2) 9 1) ∧
    SmallOdd (residual (heightMax 15 3) 10 1) ∧
    SmallOdd (residual (gap 15) 1 1) :=
  ⟨tail_small twoPeriodic,tail_small threePeriodic,tail_small gapPeriodic⟩

/-- An explicit bound for divergence along odd heights. -/
theorem diverges (b m : Nat) (late : b + 10 ≤ m) (odd : m%2 = 1) :
    (b : Int) ≤ gap 15 m := by
  have hm : 7 ≤ m := by omega
  have lo := (gapError m hm odd).1
  unfold residual at lo
  split at lo <;> omega

/-- The minimum positive even period exists. The eventual gap gain
is exactly the step size. Determining the step is a separate problem. -/
theorem recurrence :
    ∃ B k : Nat, 3 ≤ B ∧ B % 2 = 1 ∧ 0 < k ∧
      ∀ m : Nat, B ≤ m → m%2 = 1 → gap 15 (m+2*k) = gap 15 m + 2*(k : Int) := by
  obtain ⟨B,P,lo,odd,pos,even,all⟩ := gapPeriodic
  have period := (all B P lo odd pos even).mpr ⟨Nat.le_refl _, Nat.dvd_refl _⟩
  have eq : P = 2*(P/2) := by omega
  refine ⟨B,P/2,lo,odd,by omega,?_⟩
  intro m hm om
  have step := period m hm om
  rw [eq] at step
  unfold residual at step
  omega

end Strip.Fifteen
