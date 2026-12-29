import Strip.Remaining
import Strip.GapTest

/-!
# Testing the sharp gap profile without assuming either closed formula

The three-colour excess need not vanish to make it cancel from a
difference on the tail. Only two two-colour sequences survive there.
-/
namespace Strip.TailGap
open Grid Concrete Residues Neutral

set_option maxHeartbeats 2000000
variable {m t B : Nat}

theorem add (lo : 121 ≤ m) (odd : m%2=1) (even : t%2=0) :
    optimum 18 3 (m+t) = optimum 18 3 m + 12*t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t=0
    · simp [small]
    have prev := ih (t-2) (by omega) (by omega)
    have e := FinalAnchor.stable (m+(t-2)) (by omega) (by omega)
    rw [show m+(t-2)+2=m+t by omega] at e
    omega

/-- Equality of the entire sets of admissible even periods on every late tail. -/
theorem transfer (lo : 121 ≤ B) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ PeriodFrom (heightMax 18 2) 34 3 B t := by
  constructor <;> intro h n ge odd <;>
    have e := add (m := n) (by omega) odd even <;>
    have eq := h n ge odd <;>
    unfold errorNum gap heightMax at * <;> omega

theorem six (lo : 121 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 ↔ optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
  have e := add lo odd (t:=6) (by decide)
  unfold gap heightMax
  omega

theorem divisible (lo : 121 ≤ m) (odd : m%2=1) (dv : m%3=0) :
    gap 18 (m+6) = gap 18 m + 4 := by
  apply (six lo odd).mpr
  rw [Eighteen.exactMultiples m (by omega) odd dv,
      Eighteen.exactMultiples (m+6) (by omega) (by omega) (by omega)]
  omega

def Early : Prop := ∀ m, 25 ≤ m → m ≤ 119 → m%2=1 → gap 18 (m+6) = gap 18 m + 4

def Late : Prop := ∀ m, 121 ≤ m → m%2=1 → m%3 ≠ 0 →
  optimum 18 2 (m+6) = optimum 18 2 m + 68

theorem splitSix : Endpoint.Six ↔ Early ∧ Late := by
  constructor
  · intro h
    exact ⟨fun n ge _ odd => h n ge odd,
      fun n lo odd _ => (six lo odd).mp (h n (by omega) odd)⟩
  · rintro ⟨a,b⟩ n ge odd
    by_cases small : n ≤ 119
    · exact a n ge small odd
    by_cases dv : n%3=0
    · exact divisible (by omega) odd dv
    exact (six (by omega) odd).mpr (b n (by omega) odd dv)

/-- A bounded test restricted to two colours. The bound is theoretical. -/
def SameSamples (a b : Nat) : Prop := ∀ v, Sample 2 a v → Sample 2 b v

theorem equalValue {a b : Nat} (o : a%2=1) (p : b%2=1) :
    SameSamples a b ↔ Peak.value 2 a = Peak.value 2 b := by
  unfold SameSamples
  simp only [sample (j:=2) (.inl rfl) o, sample (j:=2) (.inl rfl) p]
  exact ⟨fun h => h _ rfl,fun h _ eq => eq.trans h⟩

def Finite : Prop :=
  ∀ m, 121 ≤ m → m < start + period → m%2=1 → m%3 ≠ 0 →
    Peak.value 2 m = Peak.value 2 (m+6)

private theorem norm (n : Nat) :
    Peak.value 2 n = Peak.value 2 (n+6) ↔ optimum 18 2 (n+6) = optimum 18 2 n + 68 := by
  unfold Peak.value Upper.score
  rw [if_pos rfl,if_pos rfl]
  omega

private theorem sixOdd {k : Nat} (h : k%2=1) : (k+6)%2=1 := by omega

private theorem huge : 121 ≤ start := by
  unfold start bound ShortReturn.span
  omega

theorem bounded : Finite ↔ Late := by
  have pal : 2=2 ∨ 2=3 := .inl rfl
  constructor
  · intro h n ge odd nd
    have small (k : Nat) (l : 121 ≤ k) (u : k < start + period)
        (o : k%2=1) (d : k%3 ≠ 0) : Peak.value 2 k = Peak.value 2 (k+6) :=
      h k l u o d
    apply (norm n).mp
    by_cases early : n < start + period
    · exact small n ge early odd nd
    let a := start
    let k := a+(n-a)%period
    have big : start ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_not_gt early)
    have l : a ≤ k := Nat.le_add_right _ _
    have u : k < a + period := Nat.add_lt_add_left (Nat.mod_lt _ period_pos) _
    have eq : k%period = n%period := by
      unfold k
      rw [Nat.add_mod_mod,Nat.add_sub_of_le big]
    have par (d : Nat) (dv : d ∣ period) : k%d=n%d := by
      rw [← Nat.mod_mod_of_dvd k dv,eq,Nat.mod_mod_of_dvd n dv]
    have o := (par 2 (Nat.dvd_trans (by decide : 2 ∣ 6) period_six)).trans odd
    have r := par 3 (Nat.dvd_trans (by decide : 3 ∣ 6) period_six)
    have e := small k (Nat.le_trans huge l) u o (fun h => nd (r.symm.trans h))
    have first := same pal big l odd o eq.symm
    have u' : start ≤ k+6 := Nat.le_trans l (Nat.le_add_right _ _)
    have v' : start ≤ n+6 := Nat.le_trans big (Nat.le_add_right _ _)
    have next := same pal u' v' (sixOdd o) (sixOdd odd) (by
      rw [Nat.add_mod,Nat.add_mod n,eq])
    exact first.trans (e.trans next)
  · intro h n l _ o d
    exact (norm n).mpr (h n l o d)

theorem criterion :
    (Early ∧ Finite) ∧ Endpoint.Last ↔ Profile (gap 18) 2 3 25 6 4 := by
  rw [bounded,← splitSix,Endpoint.criterion]

theorem classification :
    (Early ∧ Finite) ∧ Endpoint.Last ↔
      ∀ B t : Nat, 3 ≤ B → B%2=1 → 0 < t → t%2=0 →
        (PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t) :=
  criterion.trans (GapTest.criterion.symm.trans GapTest.iff_periods)

end Strip.TailGap
