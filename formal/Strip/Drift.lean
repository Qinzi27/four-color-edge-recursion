import Strip.Converse

/-!
# A one-sided criterion without a proposed slope

On each residue class the stride difference is eventually constant.
If the jump to the next odd height is bounded above, the stride
difference cannot increase when going from one odd class to the next.
Going around the entire cycle forces equality. A rational slope can
therefore be constructed without knowing its numerator or denominator.
-/

namespace Strip.Drift

open Affine

def JumpBound (f : Nat → Int) : Prop :=
  ∃ (C : Int) (N : Nat), ∀ m, N ≤ m → m%2 = 1 → f (m+2) - f m ≤ C

def HasSlope (f : Nat → Int) : Prop :=
  ∃ a b : Int, 0 < b ∧ Tail (residual f a b)

variable {f : Nat → Int} {B L : Nat}

/-- No positive drift of the jump sequence is possible. -/
theorem descending (h : Stable f B L) (even : L%2 = 0)
    (C : Int) (bound : ∀ m, B ≤ m → m%2 = 1 → f (m+2) - f m ≤ C)
    (m : Nat) (large : B ≤ m) (odd : m%2 = 1) :
    diff f L (m+2) ≤ diff f L m := by
  let g := fun t => f (t+2) - f t
  have step (t : Nat) : diff g L t = diff f L (t+2) - diff f L t := by
    dsimp only [diff, g]
    rw [show t+L+2 = t+2+L by omega]
    omega
  have high (i : Nat) : g (m+L*i) ≤ C := by
    apply bound _ (by omega)
    rw [Nat.add_mod, Nat.mul_mod, odd, even]
    simp
  have mono (i : Nat) :
      diff g L (m+L*i) ≤ diff g L (m+L*i+L) := by
    rw [step, step, show m+L*i+L+2 = m+L*i+2+L by omega,
        h (m+L*i+2) (by omega), h (m+L*i) (by omega)]
    exact Int.le_refl _
  have d := noRise g m L C high mono
  rw [step] at d
  omega

/-- Iteration in either direction around the finite cycle gives equality. -/
theorem same (h : Stable f B L) (pos : 0 < L) (even : L%2 = 0)
    (dec : ∀ m, B ≤ m → m%2 = 1 → diff f L (m+2) ≤ diff f L m)
    (m : Nat) (large : B ≤ m) (odd : m%2 = 1) :
    diff f L (m+2) = diff f L m := by
  have iter (i : Nat) : diff f L (m+2+2*i) ≤ diff f L (m+2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact Int.le_trans (dec _ (by omega) (by omega)) ih
  have back := iter (L/2-1)
  rw [show m+2+2*(L/2-1) = m+L by omega, h m large] at back
  exact Int.le_antisymm (dec m large odd) back

theorem construct (h : Stable f B L) (pos : 0 < L) (even : L%2 = 0)
    (jumps : JumpBound f) : HasSlope f := by
  obtain ⟨C, N, bound⟩ := jumps
  let K := 2*(B+N)+1
  have hK : B ≤ K := by unfold K; omega
  have nK : N ≤ K := by unfold K; omega
  have oK : K%2 = 1 := by unfold K; omega
  have tail : Stable f K L := fun t ht => h t (by omega)
  have dec := descending tail even C (fun t ht => bound t (by omega))
  have rise := same tail pos even dec
  have fixed (i : Nat) : diff f L (K+2*i) = diff f L K := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, rise _ (by omega) (by omega), ih]
  refine ⟨diff f L K, (L : Int), by omega, tail_of_period (B := K) pos even ?_⟩
  intro t ht ot
  have d := fixed ((t-K)/2)
  rw [show K+2*((t-K)/2) = t by omega] at d
  unfold residual
  rw [Int.natCast_add, Int.mul_add (diff f L K), ← d, Int.mul_comm (diff f L t) (L : Int)]
  unfold diff
  rw [Int.mul_sub]
  omega

theorem converse (rate : HasSlope f) : JumpBound f := by
  obtain ⟨a, b, pos, periodic⟩ := rate
  obtain ⟨C, bound⟩ := tail_bound periodic
  refine ⟨max 0 (2*C + a*2), 0, ?_⟩
  intro m _ odd
  have hi := (bound (m+2) (by omega)).2
  have lo := (bound m odd).1
  unfold residual at hi lo
  rw [Int.natCast_add, Int.mul_add] at hi
  by_cases nonpos : f (m+2) - f m ≤ 0
  · omega
  · have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ b by omega)
      (show 0 ≤ f (m+2) - f m by omega)
    rw [Int.one_mul, Int.mul_sub] at p
    omega

theorem gap_criterion (n : Nat) (hn : 0 < n) :
    JumpBound (gap n) ↔ HasSlope (gap n) := by
  obtain ⟨_, _, pos, even, h⟩ := gap_affine n hn
  exact ⟨construct h pos even, converse⟩

theorem maximum_criterion (n j : Nat) (hn : 0 < n) (hj : 0 < j) :
    JumpBound (heightMax n j) ↔ HasSlope (heightMax n j) := by
  obtain ⟨_, _, pos, even, h⟩ := eventual_affine n j hn hj
  exact ⟨construct h pos even, converse⟩

end Strip.Drift
