import Strip.Cap25
import Strip.Ten

/-!
# Six fewer two-colour counts

The list of ten heights is unchanged. Height 29 is checked before using
its bound in the proof for height 25. The remaining eight heights are
the original tests of Strip.Ten.
-/
namespace Strip.SeventyThree
open Grid TwoSmall Upper

def ceiling (m : Nat) := if m = 25 then 279 else Ten.ceiling m

def run (m : Nat) := BoardCheck.empty 18 2 m (target m+1) (ceiling m)

def tests := Ten.remaining.all run

theorem inventory :
    (Ten.remaining.map fun m => ceiling m - target m) = [5,20,4,12,2,10,8,6,4,2] ∧
    (Ten.remaining.map fun m => ceiling m - target m).sum = 73 := by
  decide +kernel

private theorem priced (ok : tests = true) : optimum 18 2 29 ≤ target 29 := by
  have x := List.all_eq_true.mp ok 29 (by decide +kernel)
  rw [run, BoardCheck.empty_iff] at x
  apply Nat.le_of_not_gt
  intro high
  have cap := Eighteen.ceiling 29 (by decide) (by decide)
  have good := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).1
  exact x _ high (by change optimum 18 2 29 ≤ 330; omega) good

theorem reduce : tests = true ↔ Ten.tests = true := by
  constructor
  · intro ok
    apply List.all_eq_true.mpr
    intro m mem
    have prev := List.all_eq_true.mp ok m mem
    by_cases at25 : m=25
    · subst m
      rw [run,BoardCheck.empty_iff] at prev
      rw [Ten.run,BoardCheck.empty_iff]
      rintro p lo _ ⟨w,len,h,rfl⟩
      have many : 2 < countWord w := by change 274+1 ≤ countWord w at lo; omega
      obtain ⟨T,K⟩ := Strip.Core.extract h many
      exact prev _ lo (Cap25.bound (priced ok) w T h len many K) ⟨w,len,h,rfl⟩
    · simpa only [Ten.run,run,ceiling,if_neg at25] using prev
  · intro ok
    apply List.all_eq_true.mpr
    intro m mem
    have prev := List.all_eq_true.mp ok m mem
    have le : ceiling m ≤ Ten.ceiling m := by
      unfold ceiling
      split
      · subst m; decide +kernel
      · exact Nat.le_refl _
    rw [Ten.run,BoardCheck.empty_iff] at prev
    rw [run,BoardCheck.empty_iff]
    exact fun p l u => prev p l (Nat.le_trans u le)

theorem exact : tests = true ↔ AnchorMove.Second := reduce.trans Ten.exact

end Strip.SeventyThree
