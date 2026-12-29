import Strip.Anchor18
import Strip.GapTest

/-!
# An exact period test using just one three-colour value above 85

The isolated value at 127 enters through a single equality. The
requirements are necessary as well as sufficient, allowing cancellation.
-/
namespace Strip.GapAnchor
open Grid Concrete Plateau Residues Neutral
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option exponentiation.threshold 900

theorem third (m : Nat) (ge : 25 ≤ m) (odd : m%2=1) (dv : m%3=0) :
    errorNum (gap 18) 2 3 m = 3*(excess m : Int) - 36 := by
  have a := Eighteen.exactMultiples m (by omega) odd dv
  have b := (Plateau.range m (by omega) odd).1
  unfold errorNum gap heightMax
  omega

theorem constant (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    excess m = excess 127 := by
  have a := Anchor18.anchor m ge odd
  unfold excess
  omega

theorem thirdTail (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) (dv : m%3=0) :
    errorNum (gap 18) 2 3 m = 3*(excess 127 : Int) - 36 := by
  rw [third m (by omega) odd dv,constant m ge odd]

/-- 81 is the first odd multiple of three at or beyond 77. -/
theorem necessary (h : Profile (gap 18) 2 3 25 6 4) : excess 81 = excess 127 := by
  have base := (h.periods 25 6 (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨Nat.le_refl _,Nat.dvd_refl _⟩
  have eq := multiple base (by decide) 8 81 (by decide) (by decide)
  change errorNum (gap 18) 2 3 129 = errorNum (gap 18) 2 3 81 at eq
  rw [thirdTail 129 (by decide) (by decide) (by decide),
    third 81 (by decide) (by decide) (by decide)] at eq
  omega

theorem flat (e : excess 81 = excess 127) (m : Nat) (ge : 81 ≤ m) (odd : m%2=1) :
    excess m = excess 127 := by
  by_cases hi : 127 ≤ m
  · exact constant m hi odd
  have l := Plateau.monotone (m:=81) (by decide) (by decide) ge odd
  have u := Plateau.monotone (n:=127) (by omega) odd (by omega) (by decide)
  omega

theorem step (e : excess 81 = excess 127) (m : Nat) (ge : 81 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 ↔ Peak.value 2 (m+6) = Peak.value 2 m := by
  have a := (Plateau.range m (by omega) odd).1
  have b := (Plateau.range (m+6) (by omega) (by omega)).1
  rw [flat e m ge odd] at a
  rw [flat e (m+6) (by omega) (by omega)] at b
  unfold gap heightMax Peak.value Upper.score
  rw [if_pos rfl,if_pos rfl]
  omega

/-- 28 initial differences, one endpoint comparison, the failure at
23, then a finite two-colour test on just two residue classes. -/
def Check : Prop :=
  Endpoint.Last ∧ excess 81 = excess 127 ∧
  (∀ m, 25 ≤ m → m < 81 → m%2=1 → gap 18 (m+6) = gap 18 m + 4) ∧
  ∀ m, 81 ≤ m → m < start+period → m%2=1 → m%3 ≠ 0 →
    ∀ v, Sample 2 m v → Sample 2 (m+6) v

theorem profile : Check ↔ Profile (gap 18) 2 3 25 6 4 := by
  constructor
  · rintro ⟨last,eq,small,big⟩
    apply GapTest.criterion.mp
    refine ⟨last,?_⟩
    intro m lo hi odd v before
    have gain : gap 18 (m+6) = gap 18 m + 4 := by
      by_cases s : m < 81
      · exact small m lo s odd
      apply (step eq m (by omega) odd).mpr
      by_cases dv : m%3=0
      · have a := Eighteen.exactMultiples m (by omega) odd dv
        have b := Eighteen.exactMultiples (m+6) (by omega) (by omega) (by omega)
        unfold Peak.value Upper.score
        rw [if_pos rfl,if_pos rfl]
        omega
      · exact ((sample (j := 2) (.inl rfl) (by omega : (m+6)%2=1)).mp
          (big m (by omega) hi odd dv _ ((sample (j := 2) (.inl rfl) odd).mpr rfl))).symm
    apply (result (by omega : (m+6)%2=1)).mpr
    have a := (result odd).mp before
    unfold errorNum at a ⊢
    omega
  · intro p
    have e := necessary p
    refine ⟨(Endpoint.criterion.mp p).2,e,fun m h _ o => p.step m h o,?_⟩
    intro m ge _ odd _ v before
    apply (sample (j := 2) (.inl rfl) (by omega : (m+6)%2=1)).mpr
    exact ((sample (j := 2) (.inl rfl) odd).mp before).trans
      ((step e m ge odd).mp (p.step m (by omega) odd)).symm

theorem periods : Check ↔
    ∀ B t : Nat, 3 ≤ B → B%2=1 → 0 < t → t%2=0 →
      (PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t) :=
  (profile.trans GapTest.criterion.symm).trans GapTest.iff_periods

end Strip.GapAnchor
