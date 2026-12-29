import Strip.TwentyChecks

/-!
# Nineteen three-colour instances suffice for the gap

The value 267 at height 23 need not be excluded to prove the sharp
period and onset. The two-colour upper bounds remain explicit.
-/
namespace Strip.Nineteen
open Grid Concrete Widths Upper TwentyChecks
set_option maxHeartbeats 2000000
variable {m B t : Nat}

theorem two (second : AnchorMove.Second) (ge : 25 ≤ m) (odd : m%2=1) :
    optimum 18 2 m = TwoSmall.target m := by
  have high : score 34 3 m (optimum 18 2 m) ≤ Bridge.bound18 m := by
    by_cases div : m%3=0
    · have high := Eighteen.ceiling m (by omega) odd
      unfold score Bridge.bound18
      repeat' first | omega | split
    have valid : Peak.ok 2 m := ⟨ge,odd⟩
    obtain ⟨k,hk,rem,small,top⟩ := Peak.peak (.inl rfl) valid
    have cap := (AnchorMove.two_iff k hk.1 hk.2).mp (second k hk.1 small hk.2 (by omega))
    unfold Bridge.bound18 at cap ⊢
    rw [rem] at cap
    have best := top m valid rfl
    unfold Peak.value at best
    rw [if_pos rfl,if_pos rfl] at best
    omega
  have low := (Lower.all18 m (by omega) odd).1
  rw [two18,if_neg (by omega),if_neg (by omega),extra18,if_neg (show m ≠ 11 by omega),
    if_neg (show m ≠ 17 by omega),if_neg (show m ≠ 23 by omega),Nat.add_zero] at low
  unfold score Bridge.bound18 at high
  unfold TwoSmall.target
  repeat' first | omega | split at *

theorem profile (second : AnchorMove.Second) (three : nineteen = true) :
    Profile (gap 18) 2 3 25 6 4 := by
  obtain ⟨first,all⟩ := tail.mp three
  apply Endpoint.sufficient
  · intro n ge odd
    have a := all n ge odd
    have b := all (n+6) (by omega) (by omega)
    have c := two second ge odd
    have d := two second (m:=n+6) (by omega) (by omega)
    unfold gap heightMax
    unfold TwoSmall.target at c d
    repeat' first | omega | split at c | split at d
  · have e := two second (m:=29) (by decide) (by decide)
    change optimum 18 2 29 = 310 at e
    omega

theorem periods (cap : TwoSmall.Reclose) (pay : TwoSmall.Pack)
    (checked : PackOptimal.tests = true) (three : nineteen = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (profile (PackOptimal.second cap pay checked) three).periods B t lo odd pos even

theorem add (lo : 81 ≤ m) (odd : m%2=1) (even : t%2=0) :
    optimum 18 3 (m+t) = optimum 18 3 m + 12*t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t=0
    · simp [small]
    have prev := ih (t-2) (by omega) (by omega)
    have e := LongStrip.stable (m+(t-2)) (by omega) (by omega)
    rw [show m+(t-2)+2=m+t by omega] at e
    omega

theorem transfer (lo : 81 ≤ B) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ PeriodFrom (heightMax 18 2) 34 3 B t := by
  constructor <;> intro h n ge odd <;>
    have e := add (m:=n) (by omega) odd even <;>
    have eq := h n ge odd <;>
    unfold errorNum gap heightMax at * <;> omega

def Early : Prop := ∀ m, 25 ≤ m → m ≤ 79 → m%2=1 → gap 18 (m+6) = gap 18 m + 4

def Late : Prop := ∀ m, 81 ≤ m → m%2=1 → m%3 ≠ 0 →
  optimum 18 2 (m+6) = optimum 18 2 m + 68

theorem splitSix : Endpoint.Six ↔ Early ∧ Late := by
  have same (m : Nat) (lo : 81 ≤ m) (odd : m%2=1) :
      gap 18 (m+6) = gap 18 m + 4 ↔ optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
    have e := add lo odd (t:=6) (by decide)
    unfold gap heightMax
    omega
  constructor
  · intro h
    exact ⟨fun n ge _ odd => h n ge odd,
      fun n lo odd _ => (same n lo odd).mp (h n (by omega) odd)⟩
  · rintro ⟨a,b⟩ n ge odd
    by_cases small : n ≤ 79
    · exact a n ge small odd
    apply (same n (by omega) odd).mpr
    by_cases dv : n%3=0
    · rw [Eighteen.exactMultiples n (by omega) odd dv,
        Eighteen.exactMultiples (n+6) (by omega) (by omega) (by omega)]
      omega
    exact b n (by omega) odd dv

theorem criterion : Profile (gap 18) 2 3 25 6 4 ↔ (Early ∧ Late) ∧ Endpoint.Last := by
  rw [Endpoint.criterion,splitSix]

end Strip.Nineteen
