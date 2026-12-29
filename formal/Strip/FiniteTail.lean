import Strip.Peak
import Strip.PathComplete

/-!
# Two finite tests stated solely on the original grid

These tests do not quantify over unbounded heights or assume coverage by
an external search. A separate route uses local certificates on the exact
two-sided transition graph. Neither test is evaluated by this module.
-/

namespace Strip.FiniteTail

open Grid Widths Upper Concrete

set_option maxHeartbeats 2000000

/-- No check is requested at a two-colour multiple of three. -/
def Tests : Prop :=
  (∀ m, 25 ≤ m → m < Peak.limit 2 → m%2 = 1 → m%3 ≠ 0 →
    score 34 3 m (optimum 18 2 m) ≤ Bridge.bound18 m) ∧
  (∀ m, 23 ≤ m → m < Peak.limit 3 → m%2 = 1 →
    score 12 1 m (optimum 18 3 m) ≤ -10)

def Caps : Prop :=
  (∀ m, 25 ≤ m → m%2 = 1 → score 34 3 m (optimum 18 2 m) ≤ Bridge.bound18 m) ∧
  (∀ m, 23 ≤ m → m%2 = 1 → score 12 1 m (optimum 18 3 m) ≤ -10)

def Formulas : Prop :=
  (∀ m, 25 ≤ m → m%2 = 1 →
    optimum 18 2 m = 34*(m/3)+2+(if m%3 = 2 then 2 else 0)) ∧
  (∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10)

/-- The finite tests and the two global upper bounds are equivalent. -/
theorem reduction : Tests ↔ Caps := by
  constructor
  · rintro ⟨two,three⟩
    constructor
    · intro m late odd
      by_cases div : m%3 = 0
      · have high := Eighteen.ceiling m (by omega) odd
        unfold score Bridge.bound18
        split <;> first | omega | split <;> omega
      have valid : Peak.ok 2 m := ⟨late,odd⟩
      obtain ⟨k,hk,rem,small,top⟩ := Peak.peak (.inl rfl) valid
      have cap := two k hk.1 small hk.2 (by omega)
      unfold Bridge.bound18 at cap ⊢
      rw [rem] at cap
      have best := top m valid rfl
      unfold Peak.value at best
      rw [if_pos rfl,if_pos rfl] at best
      omega
    · intro m late odd
      have valid : Peak.ok 3 m := ⟨late,odd⟩
      obtain ⟨k,hk,_,small,top⟩ := Peak.peak (.inr rfl) valid
      have cap := three k hk.1 small hk.2
      have best := top m valid rfl
      unfold Peak.value at best
      rw [if_neg (by decide),if_neg (by decide)] at best
      omega
  · exact fun h => ⟨fun m lo _ odd _ => h.1 m lo odd,fun m lo _ odd => h.2 m lo odd⟩

/-- Certified lower boards supply both reverse inequalities. -/
theorem sharp : Caps ↔ Formulas := by
  constructor
  · intro h
    constructor
    · intro m late odd
      have high := h.1 m late odd
      have low := (Lower.all18 m (by omega) odd).1
      rw [two18,if_neg (by omega),if_neg (by omega),extra18,if_neg (show m ≠ 11 by omega),
        if_neg (show m ≠ 17 by omega),if_neg (show m ≠ 23 by omega),Nat.add_zero] at low
      unfold score Bridge.bound18 at high
      repeat' first | omega | split at *
    · intro m late odd
      have high := h.2 m late odd
      have low := (Lower.all18 m (by omega) odd).2
      rw [three18,if_neg (by omega),if_neg (by omega),bonus18,if_neg (by omega),
        if_neg (by omega),if_neg (by omega),Nat.add_zero] at low
      unfold score at high
      omega
  · intro h
    constructor
    · intro m late odd
      rw [h.1 m late odd]
      unfold score Bridge.bound18
      repeat' first | omega | split
    · intro m late odd
      rw [h.2 m late odd]
      unfold score
      omega

theorem finite_iff : Tests ↔ Formulas := reduction.trans sharp

/-- These are certificates over the actual transition relation. -/
theorem localTest (a : PathCap.Two) (b : PathCap.Three) : Tests := by
  apply reduction.mpr
  constructor
  · intro m late odd
    obtain ⟨w,len,real,count⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
    simpa only [len,count] using PathCap.two a real (by omega) (by omega)
  · intro m late odd
    obtain ⟨w,len,real,count⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
    simpa only [len,count] using PathCap.three b real (by omega) (by omega)

/-- Neither of the local certificate problems asks for stronger bounds
than the finite tests. This is an existence result, not a table dump. -/
theorem tables_iff : (Nonempty PathCap.Two ∧ Nonempty PathCap.Three) ↔ Tests := by
  constructor
  · rintro ⟨⟨a⟩,⟨b⟩⟩
    exact localTest a b
  · intro h
    obtain ⟨two,three⟩ := reduction.mp h
    constructor
    · apply PathComplete.two_iff.mpr
      intro w real late odd
      have high := two _ late odd
      have le := (optimum_spec 18 2 w.length (by decide) (by decide) (by omega)).2 _
        ⟨w,rfl,real,rfl⟩
      unfold score at high ⊢
      omega
    · apply PathComplete.three_iff.mpr
      intro w real late odd
      have high := three _ late odd
      have le := (optimum_spec 18 3 w.length (by decide) (by decide) (by omega)).2 _
        ⟨w,rfl,real,rfl⟩
      unfold score at high ⊢
      omega

/-- The older external scan hypotheses would also imply the tests.
No identification of the two state spaces is needed. -/
theorem fromScans {N : Nat} {S : Type} (C : TailCut.Checks N S) : Tests :=
  finite_iff.mpr ⟨TailCut.two C.E C.twoCovered,TailCut.three C.R C.threeCovered⟩

theorem exact (h : Tests) (m : Nat) (late : 25 ≤ m) (odd : m%2 = 1) :
    errorNum (gap 18) 2 3 m = TailCut.target m := by
  have a := (finite_iff.mp h).1 m late odd
  have b := (finite_iff.mp h).2 m (by omega) odd
  unfold errorNum gap heightMax TailCut.target
  repeat' first | omega | split at *

theorem exceptional (h : Tests) : errorNum (gap 18) 2 3 23 ≤ 20 := by
  have a := (Lower.all18 23 (by decide) (by decide)).1
  change 244 ≤ optimum 18 2 23 at a
  have b := (finite_iff.mp h).2 23 (by decide) (by decide)
  unfold errorNum gap heightMax
  omega

theorem profile (h : Tests) : Profile (gap 18) 2 3 25 6 4 := by
  apply Endpoint.criterion.mpr
  constructor
  · intro m ge odd
    have a := exact h m ge odd
    have b := exact h (m+6) (by omega) (by omega)
    have same : TailCut.target (m+6) = TailCut.target m := by unfold TailCut.target; simp
    rw [same] at b
    unfold errorNum at a b
    omega
  · have a := exceptional h
    have b := exact h 29 (by decide) (by decide)
    rw [show TailCut.target 29 = 26 by decide] at b
    unfold errorNum at a b
    unfold Endpoint.Last
    omega

theorem periods (h : Tests) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2 = 1) (pos : 0 < t) (even : t%2 = 0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (profile h).periods B t lo odd pos even

theorem viaTables (a : PathCap.Two) (b : PathCap.Three) :
    Profile (gap 18) 2 3 25 6 4 :=
  profile (localTest a b)

end Strip.FiniteTail
