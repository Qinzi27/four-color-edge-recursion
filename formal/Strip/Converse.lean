import Strip.Main

/-!
# Equivalence and uniqueness

For a proposed rational slope, the scaled odd error is sublinear precisely
when it has a periodic tail. No common-slope assertion for even heights
enters the argument.
-/

namespace Strip

/-- Every periodic odd tail is bounded in absolute value. The bound
includes the odd heights below the start, and uses no division by P. -/
theorem tail_bound {f : Nat → Int} (h : Tail f) :
    ∃ C : Int, ∀ m : Nat, m % 2 = 1 → -C ≤ f m ∧ f m ≤ C := by
  obtain ⟨M, P, hm, om, hp, ep, all⟩ := h
  have period := (all M P hm om hp ep).mpr ⟨Nat.le_refl _, Nat.dvd_refl _⟩
  have finite (n : Nat) : ∃ C : Int, ∀ i : Nat, i < n → -C ≤ f i ∧ f i ≤ C := by
    induction n with
    | zero => exact ⟨0, fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨C, bd⟩ := ih
      refine ⟨max C (max (f n) (-f n)), ?_⟩
      intro i hi
      by_cases e : i = n
      · subst i
        omega
      · have le := bd i (by omega)
        omega
  obtain ⟨C, init⟩ := finite (M+P)
  refine ⟨C, ?_⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro odd
    by_cases short : m < M+P
    · exact init m short
    · have back := ih (m-P) (by omega) (by omega)
      have eq := period (m-P) (by omega) (by omega)
      rw [show m-P+P = m by omega] at eq
      rw [eq]
      exact back

/-- A constant bound is o(m) in the integer tolerance convention. -/
theorem tail_small {f : Nat → Int} (h : Tail f) : SmallOdd f := by
  obtain ⟨C, bound⟩ := tail_bound h
  intro s hs
  refine ⟨(s*C).toNat, ?_⟩
  intro m hm odd
  obtain ⟨lo, hi⟩ := bound m odd
  have l := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hs)
  have u := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hs)
  rw [Int.mul_neg] at l
  omega

/-- Complete equivalence for the actual grid gap. -/
theorem grid_iff (n : Nat) (hn : 0 < n) (a b : Int) :
    SmallOdd (Affine.residual (gap n) a b) ↔ Tail (Affine.residual (gap n) a b) :=
  ⟨grid_periodic n hn a b, tail_small⟩

def Canonical (f : Nat → Int) (M P : Nat) : Prop :=
  3 ≤ M ∧ M % 2 = 1 ∧ 0 < P ∧ P % 2 = 0 ∧
  ∀ B t : Nat, 3 ≤ B → B % 2 = 1 → 0 < t → t % 2 = 0 →
    (Cycles.OddFrom f B t ↔ M ≤ B ∧ P ∣ t)

/-- Comparing two proposed classifications forces both coordinates. -/
theorem canonical_unique {f : Nat → Int} {M P N Q : Nat}
    (h : Canonical f M P) (g : Canonical f N Q) : M = N ∧ P = Q := by
  obtain ⟨m, om, p, ep, a⟩ := h
  obtain ⟨n, on', q, eq, b⟩ := g
  have h₁ := (a N Q n on' q eq).mp
    ((b N Q n on' q eq).mpr ⟨Nat.le_refl _, Nat.dvd_refl _⟩)
  have h₂ := (b M P m om p ep).mp
    ((a M P m om p ep).mpr ⟨Nat.le_refl _, Nat.dvd_refl _⟩)
  exact ⟨Nat.le_antisymm h₁.1 h₂.1, Nat.dvd_antisymm h₁.2 h₂.2⟩

/-- Both existence and uniqueness with the real board gap as conclusion. -/
theorem grid_unique (n : Nat) (hn : 0 < n) (a b : Int)
    (est : SmallOdd (Affine.residual (gap n) a b)) :
    ∃ M P : Nat, Canonical (Affine.residual (gap n) a b) M P ∧
      ∀ N Q, Canonical (Affine.residual (gap n) a b) N Q → M = N ∧ P = Q := by
  obtain ⟨M, P, h⟩ := grid_periodic n hn a b est
  exact ⟨M, P, h, fun _ _ other => canonical_unique h other⟩

end Strip
