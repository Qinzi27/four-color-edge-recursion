import Strip.Cost
import Strip.Examples
import Strip.Widths
import Strip.Converse

/-!
# A sharp small rectangle and bounded three-colour errors

The small rectangle uses only the three-row witnesses. The two tail
implications are instantiated by the explicit families in Strip.Lower.
-/

namespace Strip.Sharp

open Grid Widths

theorem thin18 : optimum 18 2 3 = 36 ∧ optimum 18 3 3 = 36 ∧ gap 18 3 = 0 := by
  obtain ⟨_, _, a, b⟩ := Examples.lower
  have c := Cost.upper 18 2 3 (by decide) (by decide) (by decide)
  have d := Cost.upper 18 3 3 (by decide) (by decide) (by decide)
  unfold gap heightMax
  omega

/-- The error is bounded at all odd heights starting at three.
Its tail admits a least period and an earliest onset. -/
def Rate (n : Nat) (a C : Int) : Prop :=
  (∀ m : Nat, 3 ≤ m → m % 2 = 1 →
    -C ≤ Affine.residual (heightMax n 3) a 1 m ∧
    Affine.residual (heightMax n 3) a 1 m ≤ 0) ∧
  SmallOdd (Affine.residual (heightMax n 3) a 1) ∧
  Tail (Affine.residual (heightMax n 3) a 1)

private theorem rate {n : Nat} (hn : 0 < n) (a C : Int) (pos : 0 ≤ C)
    (bound : ∀ m : Nat, 3 ≤ m → m % 2 = 1 →
      -C ≤ Affine.residual (heightMax n 3) a 1 m ∧
      Affine.residual (heightMax n 3) a 1 m ≤ 0) : Rate n a C := by
  obtain ⟨B, L, hl, even, st⟩ := eventual_affine n 3 hn (by decide)
  have steady : Affine.Stable (Affine.residual (heightMax n 3) a 1) (max B 3) L :=
    fun m hm => Affine.residual_stable st a 1 m (by omega)
  have period := Affine.stable_bounded_odd steady even C (fun m hm odd => by
    obtain ⟨lo, hi⟩ := bound m (by omega) odd
    exact ⟨lo, Int.le_trans hi pos⟩)
  have tail := tail_of_period hl even period
  exact ⟨bound, tail_small tail, tail⟩

theorem of15 (data : Inputs) : Rate 15 10 8 := by
  apply rate (n := 15) (by decide) 10 8 (by decide)
  intro m hm odd
  have lo := (lower15 data m hm odd).2
  have hi := Cost.upper 15 3 m (by decide) (by decide) (by omega)
  unfold Affine.residual heightMax
  rw [Int.one_mul]
  unfold three15 at lo
  split at lo
  · omega
  · split at lo <;> omega

theorem of18 (data : Inputs) : Rate 18 12 10 := by
  apply rate (n := 18) (by decide) 12 10 (by decide)
  intro m hm odd
  have lo := (lower18 data m hm odd).2
  have hi := Cost.upper 18 3 m (by decide) (by decide) (by omega)
  unfold Affine.residual heightMax
  rw [Int.one_mul]
  unfold three18 at lo
  split at lo
  · omega
  · split at lo <;> omega

end Strip.Sharp
