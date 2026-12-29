import Strip.Anchor18
import Strip.CrossCap

/-!
# A single exceptional weight suffices at height twenty-three

The tail needs the exact three-colour value only from height twenty-five.
At height twenty-three the geometric bound leaves the weight 268 as
the sole obstacle to an upper bound of 267. Together with the two-colour
value 310 at height twenty-nine, this gives the joint bound 577 in
Endpoint.sufficient. The two lower boards in Endpoint.opposite have
combined weight 582, forcing a gap increase of at least five.
-/

namespace Strip.PeriodForty
open Grid Widths Upper Concrete

set_option maxHeartbeats 2000000

/-- Optimise each residue separately. For a multiple of three the
two-colour ceiling already agrees with the constructed board. -/
theorem twoFormula (two : AnchorMove.Second) (m : Nat) (ge : 25 ≤ m) (odd : m%2=1) :
    optimum 18 2 m = 34*(m/3)+2+(if m%3 = 2 then 2 else 0) := by
  have low := (Lower.all18 m (by omega) odd).1
  rw [two18,if_neg (by omega),if_neg (by omega),extra18,if_neg (show m ≠ 11 by omega),
    if_neg (show m ≠ 17 by omega),if_neg (show m ≠ 23 by omega),Nat.add_zero] at low
  by_cases div : m%3 = 0
  · have high := Eighteen.ceiling m (by omega) odd
    rw [if_neg (show m%3 ≠ 2 by omega)] at low ⊢
    omega
  have valid : Peak.ok 2 m := ⟨ge,odd⟩
  obtain ⟨k,hk,rem,small,top⟩ := Peak.peak (.inl rfl) valid
  have cap := (AnchorMove.two_iff k hk.1 hk.2).mp (two k hk.1 small hk.2 (by omega))
  have best := top m valid rfl
  unfold Peak.value at best
  rw [if_pos rfl,if_pos rfl] at best
  unfold Bridge.bound18 at cap
  rw [rem] at cap
  unfold score at best cap
  repeat' first | omega | split at *

/-- This is a conditional bound at height twenty-three. The only
board test is for the single weight allowed by the geometric ceiling. -/
theorem exceptional (one : BoardCheck.empty 18 3 23 268 268 = true) :
    optimum 18 3 23 ≤ 267 := by
  have upper := CrossCap.upper 23 (by decide)
  have attained := (optimum_spec 18 3 23 (by decide) (by decide) (by decide)).1
  rw [BoardCheck.empty_iff] at one
  apply Nat.le_of_not_gt
  intro large
  exact one _ (by omega) (by omega) attained

theorem profile (two : AnchorMove.Second)
    (late : ∀ m, 25 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10)
    (one : BoardCheck.empty 18 3 23 268 268 = true) :
    Profile (gap 18) 2 3 25 6 4 := by
  apply Endpoint.sufficient
  · intro m ge odd
    have a := twoFormula two m ge odd
    have b := twoFormula two (m+6) (by omega) (by omega)
    have c := late m ge odd
    have d := late (m+6) (by omega) (by omega)
    rw [show (m+6)%3=m%3 by omega] at b
    unfold gap heightMax
    omega
  · have a := exceptional one
    have b := twoFormula two 29 (by decide) (by decide)
    change optimum 18 2 29 = 310 at b
    omega

theorem periods (two : AnchorMove.Second)
    (late : ∀ m, 25 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10)
    (one : BoardCheck.empty 18 3 23 268 268 = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (profile two late one).periods B t lo odd pos even

end Strip.PeriodForty
