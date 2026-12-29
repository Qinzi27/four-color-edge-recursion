import Strip.Covered
import Strip.CapShorten
import Strip.RepeatCuts

/-!
# The least eventual period from standard-row density

Across six rows the two optima gain 72 and 68. Integrality gives
the reverse divisibility. A last discrepancy argument also gives an
interval for the least odd onset without assuming either sharp formula.
-/
namespace Strip.SixPeriod
open Grid Concrete RepeatCuts TwoSmall

theorem extend : Longer := by
  rintro w T h many k ⟨y,l,u,Y⟩
  exact CapRows.extendAt h many k (by omega) (by omega) Y 2

theorem contract : Shorter :=
  fun _ _ h many k _ _ _ y z g lo hi tk => CapRows.shorten h many k y z g lo hi tk

theorem two (density : Density) (m : Nat) (ge : 79 ≤ m) (odd : m%2=1) :
    optimum 18 2 (m+6) = optimum 18 2 m + 68 :=
  Nat.le_antisymm (shrink density contract m ge odd) (grow density extend m (by omega) odd)

theorem step (density : Density) (m : Nat) (ge : 81 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 := by
  have a := two density m (by omega) odd
  have b := Nineteen.add (m:=m) (t:=6) (by omega) odd (by decide)
  unfold gap heightMax
  omega

theorem period (density : Density) : PeriodFrom (gap 18) 2 3 81 6 := by
  intro m ge odd
  have a := step density m ge odd
  unfold errorNum
  omega

theorem least (density : Density) (t : Nat) (_pos : 0 < t) (even : t%2=0) :
    (∃ B, 3 ≤ B ∧ B%2=1 ∧ PeriodFrom (gap 18) 2 3 B t) ↔ 6 ∣ t := by
  constructor
  · rintro ⟨B,_,_,p⟩
    exact Combining.dvd18 B t even p
  · rintro ⟨k,rfl⟩
    exact ⟨81,by decide,by decide,multiple (period density) (by decide) k⟩

theorem late : ∀ B t, 3 ≤ B → B%2=1 → 0 < t → t%2=0 →
    PeriodFrom (gap 18) 2 3 B t → 17 ≤ B := by
  intro B t lo odd pos even p
  obtain ⟨k,rfl⟩ := Combining.dvd18 B t even p
  by_cases h : 17 ≤ B
  · exact h
  have same := multiple p even 2 15 (by omega) (by decide)
  have l := (Lower.all18 15 (by decide) (by decide)).2
  change 172 ≤ optimum 18 3 15 at l
  have a := Eighteen.exactMultiples 15 (by decide) (by decide) (by decide)
  have b := Eighteen.exactMultiples (15+6*k*2) (by omega) (by omega) (by omega)
  have c := Covered.bound (15+6*k*2) (by omega)
  unfold errorNum gap heightMax at same
  omega

theorem locate (density : Density) :
    ∃ B, 17 ≤ B ∧ B ≤ 81 ∧ Profile (gap 18) 2 3 B 6 4 := by
  let good := fun b => ∀ m : Nat, b ≤ m → m%2=1 → gap 18 (m+6) = gap 18 m + 4
  suffices rec : ∀ b, 3 ≤ b → b%2=1 → good b →
      ∃ c, 17 ≤ c ∧ c ≤ b ∧ Profile (gap 18) 2 3 c 6 4 from
    rec 81 (by decide) (by decide) (step density)
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro ge odd ok
    have per : PeriodFrom (gap 18) 2 3 b 6 := by
      intro m gm om
      have s := ok m gm om
      unfold errorNum
      omega
    have min := late b 6 ge odd (by decide) (by decide) per
    by_cases prev : gap 18 (b-2+6) = gap 18 (b-2) + 4
    · have earlier : good (b-2) := by
        intro m gm om
        by_cases old : b ≤ m
        · exact ok m old om
        rwa [show m=b-2 by omega]
      obtain ⟨c,l,u,t⟩ := ih (b-2) (by omega) (by omega) (by omega) earlier
      exact ⟨c,l,by omega,t⟩
    refine ⟨b,min,Nat.le_refl _,certify ⟨ge,odd,by decide,by decide,by decide⟩ (by decide)
      ok (.inr ⟨b-2,by omega,by omega,?_⟩) ?_⟩
    · unfold errorNum
      omega
    · exact fun B t _ _ _ e p => Combining.dvd18 B t e p

def Early := ∀ m, 25 ≤ m → m ≤ 79 → m%2=1 → gap 18 (m+6) = gap 18 m + 4

theorem onset (density : Density) :
    Profile (gap 18) 2 3 25 6 4 ↔ Early ∧ Endpoint.Last := by
  rw [Endpoint.criterion]
  constructor
  · exact fun ⟨s,b⟩ => ⟨fun m l _ o => s m l o,b⟩
  · rintro ⟨s,b⟩
    refine ⟨?_,b⟩
    intro m l o
    by_cases early : m ≤ 79
    · exact s m l early o
    exact step density m (by omega) o

end Strip.SixPeriod
