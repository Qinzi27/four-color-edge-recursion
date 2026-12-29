import Strip.Early18
import Strip.Review
import Strip.GlobalUpper
import Strip.HalfDown
import Strip.FirstCharge
import Strip.SixtyEight

/-!
# Reduction to two colours alone
The finite denial determines the entire three-colour tail at once.
For the onset it leaves a test on eight two-colour increments and the
preceding failure. No assertion of a fixed common intercept is needed.
-/
namespace Strip.Final18
open Grid Concrete

theorem exactThree (deny : Bridge31.Denial) (m : Nat) (ge : 23 ≤ m) (odd : m%2=1) :
    optimum 18 3 m = 12*m-10 := by
  obtain ⟨w,len,h,count⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  have a := GlobalUpper.upper deny h (by omega) (by omega)
  have l := (AnchorCheck.bracket m ge odd).1
  omega

theorem tests (deny : Bridge31.Denial) : AnchorCheck.tests 37 = true := by
  apply List.all_eq_true.mpr
  intro m mem
  have range := (AnchorCheck.height 37 m).mp mem
  rw [AnchorCheck.check,BoardCheck.empty_iff]
  rintro p lo _ ⟨w,len,h,pins⟩
  have cap := GlobalUpper.upper deny h (by omega) (by omega)
  omega

theorem formulas (deny : Bridge31.Denial) :
    FiniteTail.Formulas ↔ SeventyThree.tests = true := by
  have ⟨a,b⟩ := Period18.thirtyEight.mp (tests deny)
  rw [Review.sharp]
  exact ⟨fun ok => ok.1,fun ok => ⟨ok,a,b⟩⟩

theorem profile (deny : Bridge31.Denial) (check : SeventyThree.tests = true) :
    Profile (gap 18) 2 3 25 6 4 :=
  Review.classified check (Period18.thirtyEight.mp (tests deny)).1

def Gain (m : Nat) := optimum 18 2 (m+6) = optimum 18 2 m + 68

theorem gain37 : Gain 37 :=
  Nat.le_antisymm HalfEnd.down37 (FirstCharge.grow 37 (.inl rfl))

theorem gain65 : Gain 65 :=
  Nat.le_antisymm HalfEnd.down65 (FirstCharge.grow 65 (.inr rfl))

def remaining := [25,29,31,35,41,47,53,59]

def Checks : Prop := (∀ m ∈ remaining, Gain m) ∧ ¬ Gain 23

theorem list : 23 :: remaining =
    [23,25,29,31,35,41,47,53,59] ∧
    (23 :: remaining).length = 9 := by decide +kernel

theorem two (m : Nat) (ge : 61 ≤ m) (odd : m%2=1) : Gain m := by
  by_cases high : 69 ≤ m
  · exact Early18.two m high odd
  · by_cases div : m%3=0
    · unfold Gain
      rw [Eighteen.exactMultiples m (by omega) odd div,
          Eighteen.exactMultiples (m+6) (by omega) (by omega) (by omega)]
      omega
    by_cases top : m=65
    · subst m; exact gain65
    exact Early18.first m (by omega) odd (by omega)

theorem step (deny : Bridge31.Denial) (m : Nat) (ge : 61 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 := by
  have a := two m ge odd
  unfold Gain at a
  unfold gap heightMax
  rw [exactThree deny m (by omega) odd,exactThree deny (m+6) (by omega) (by omega)]
  omega

theorem locate (deny : Bridge31.Denial) :
    ∃ B, 17 ≤ B ∧ B ≤ 61 ∧ Profile (gap 18) 2 3 B 6 4 := by
  obtain ⟨B,lb,_,pr⟩ := Period18.onset
  have s : PeriodFrom (gap 18) 2 3 61 6 := by
    intro m l o
    have := step deny m l o
    unfold errorNum
    omega
  exact ⟨B,lb,((pr.periods 61 6 (by decide) (by decide) (by decide) (by decide)).mp s).1,pr⟩

theorem increments : ((∀ m, 25 ≤ m → m%2=1 → Gain m) ∧ ¬ Gain 23) ↔ Checks := by
  constructor
  · rintro ⟨ok,last⟩
    refine ⟨?_,last⟩
    intro m mem
    simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at mem
    exact ok m (by omega) (by omega)
  · rintro ⟨check,bad⟩
    refine ⟨?_,bad⟩
    intro m ge odd
    by_cases late : 61 ≤ m
    · exact two m late odd
    by_cases div : m%3=0
    · unfold Gain
      rw [Eighteen.exactMultiples m (by omega) odd div,
          Eighteen.exactMultiples (m+6) (by omega) (by omega) (by omega)]
      omega
    by_cases first : 41 ≤ m ∧ m%3=1
    · exact Early18.first m first.1 odd first.2
    by_cases top : m=37
    · subst m; exact gain37
    exact check m (by simp only [remaining,List.mem_cons,List.not_mem_nil,or_false];omega)

theorem iff9 (deny : Bridge31.Denial) : Profile (gap 18) 2 3 25 6 4 ↔ Checks := by
  have eq (m : Nat) (big : 23 ≤ m) (odd : m%2=1) :
      gap 18 (m+6) = gap 18 m + 4 ↔ Gain m := by
    unfold Gain gap heightMax
    rw [exactThree deny m big odd,exactThree deny (m+6) (by omega) (by omega)]
    omega
  rw [← increments,Endpoint.criterion]
  have last : Endpoint.Last ↔ ¬ Gain 23 := not_congr (eq 23 (by decide) (by decide))
  rw [last]
  exact and_congr (forall_congr' fun m => forall_congr' fun ge =>
    forall_congr' fun odd => eq m (by omega) odd) Iff.rfl

end Strip.Final18
