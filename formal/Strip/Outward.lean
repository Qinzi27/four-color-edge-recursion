import Strip.Shift

/-!
# One-sided obstruction by propagation away from a possible side tree

On the dry row the only possible side tree is in column a. A run
heading away from a can never reach a new side tree, so every new
base admits another turn. A run heading towards a is stopped by a
single missing base. Neither argument uses the width modulo three.
-/

namespace Strip.Outward

open Grid Prune Cells Cost Chart Band Shift

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {y z : Nat} {a i j k : Fin n}

/-- Column i is strictly between a and j. -/
private def Away (a i j : Fin n) : Prop :=
  (a.val < i.val ∧ i.val < j.val) ∨ (j.val < i.val ∧ i.val < a.val)

private theorem farther (dir : Away a i j) (ij : Near i j) (jk : Near j k)
    (ki : k ≠ i) : Away a j k := by
  unfold Away at dir ⊢
  unfold Near Next at ij jk
  omega

/-- Remaining distance to the boundary opposite a. -/
private def leftOver (a j : Fin n) : Nat :=
  if a.val < j.val then n-j.val else j.val

private theorem less (dir : Away a j k) : leftOver a k < leftOver a j := by
  unfold Away at dir
  unfold leftOver
  split <;> split <;> omega

private theorem impossible (D : Data w T) (R : WeakPair w T y z)
    (lone : ∀ b : Fin n, (y,b) ∈ T → ¬ Centre b → b = a)
    (E : Run D y z i j) (ci : Centre i) (dir : Away a i j) : False := by
  have none (m : Nat) : ∀ p q : Fin n, leftOver a q = m →
      Run D y z p q → Centre p → Away a p q → False := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p q size run cp away
      obtain ⟨b, qb, bp, tb, pal⟩ := forwardBase D R run cp
      have qbDir := farther away run.1.near qb bp
      have cb : Centre b := by
        apply Classical.byContradiction
        intro out
        have same := lone b tb out
        unfold Away at qbDir
        omega
      have zb := (liftCentre D R.dry tb cb R.step).1
      have yes : Pal D (D.L (z,b) (z,q)) := by
        rw [D.rev _ _ zb run.1.toTree (row z (nearFlip qb))]
        exact pal
      obtain ⟨c, bc, cq, fresh⟩ :=
        turnAt D R ⟨nearFlip qb, tb, zb, run.1.toTree⟩ cb yes
      have bcDir := farther qbDir qb bc cq
      have lt₁ := less qbDir
      have lt₂ := less bcDir
      exact ih (leftOver a c) (by omega) b c rfl fresh cb bcDir
  exact none _ i j rfl E ci dir

/-- The given link points from i towards a through j. A non-palette
edge requires the forbidden next base. A palette edge turns at i,
giving an outward run that cannot stop before reaching the boundary. -/
theorem block (D : Data w T) (dry : Dry w T y) (step : Next y z) (mid : Mid w z)
    (E : Link T y z i j) (ci : Centre i) (a : Fin n)
    (lone : ∀ b : Fin n, (y,b) ∈ T → ¬ Centre b → b = a)
    (back : ∀ k : Fin n, Near j k → k ≠ i → (y,k) ∉ T)
    (orientation : (a.val < j.val ∧ j.val < i.val) ∨
      (i.val < j.val ∧ j.val < a.val)) : False := by
  have R : WeakPair w T y z := ⟨dry, step, mid⟩
  by_cases yes : Pal D (D.L (z,i) (z,j))
  · obtain ⟨k, ik, kj, run⟩ := turnAt D R E ci yes
    have dir : Away a j i := orientation
    exact impossible D R lone run ci (farther dir (nearFlip E.near) ik kj)
  · obtain ⟨k, jk, ki, hit, _⟩ := forwardBase D R ⟨E, yes⟩ ci
    exact back k jk ki hit

end Strip.Outward
