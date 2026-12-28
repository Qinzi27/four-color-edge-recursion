import Strip.Cycles

/-!
# Eventual affinity along residue classes

A discrete convexity inequality with a fixed stride is enough. After
subtracting a linear majorant, no subsequence along that stride can rise.
The sum of one window of increments is then a nonpositive, nondecreasing
integer. It eventually stabilizes. Telescoping shows that *each* increment
is by then repeated. This argument requires no prior asymptotic formula.
-/

namespace Strip.Affine

/-- A stride difference, with integer rather than truncated subtraction. -/
def diff (f : Nat → Int) (L m : Nat) : Int := f (m + L) - f m

/-- Equal successive increments along each residue class. -/
def Stable (f : Nat → Int) (B L : Nat) : Prop :=
  ∀ m, B ≤ m → diff f L (m+L) = diff f L m

/-- A bounded-above integer sequence with nondecreasing stride increments
cannot initially rise along that progression. The bound is needed only
on the progression, which will later consist entirely of odd heights. -/
theorem noRise (f : Nat → Int) (m L : Nat) (K : Int)
    (bound : ∀ i : Nat, f (m+L*i) ≤ K)
    (mono : ∀ i : Nat, diff f L (m+L*i) ≤ diff f L (m+L*i+L)) :
    diff f L m ≤ 0 := by
  by_cases h : diff f L m ≤ 0
  · exact h
  · have grow (i : Nat) :
        1 ≤ diff f L (m+L*i) ∧ f m + (i : Int) ≤ f (m+L*i) := by
      induction i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, Int.ofNat_zero, Int.add_zero]
        omega
      | succ i ih =>
        have hi := mono i
        rw [Nat.mul_succ, ← Nat.add_assoc]
        unfold diff at *
        omega
    let k := (K - f m).toNat + 1
    have hk := (grow k).2
    have hu := bound k
    dsimp [k] at hk hu
    omega

/-- A nondecreasing, nonpositive integer tail becomes constant. The
induction measure counts the strict increases still possible. -/
theorem constantTail (g : Nat → Int) (B : Nat)
    (nonpos : ∀ m, B ≤ m → g m ≤ 0)
    (mono : ∀ m, B ≤ m → g m ≤ g (m+1)) :
    ∃ M, B ≤ M ∧ ∀ m, M ≤ m → g m = g M := by
  have le (i : Nat) (hi : B ≤ i) (k : Nat) : g i ≤ g (i+k) := by
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih => exact Int.le_trans ih (mono (i+k) (by omega))
  have aux (fuel : Nat) (i : Nat) (hi : B ≤ i)
      (cap : -(fuel : Int) ≤ g i) :
      ∃ M, B ≤ M ∧ ∀ m, M ≤ m → g m = g M := by
    induction fuel generalizing i with
    | zero =>
      refine ⟨i, hi, ?_⟩
      intro m hm
      have hu := nonpos m (by omega)
      have hl := le i hi (m-i)
      rw [show i + (m-i) = m by omega] at hl
      omega
    | succ fuel ih =>
      by_cases better : ∃ r, i ≤ r ∧ g i < g r
      · obtain ⟨r, hr, hgr⟩ := better
        exact ih r (by omega) (by omega)
      · refine ⟨i, hi, ?_⟩
        intro m hm
        have hl := le i hi (m-i)
        rw [show i + (m-i) = m by omega] at hl
        have hn : ¬ g i < g m := fun h => better ⟨m, hm, h⟩
        omega
  exact aux (-g B).toNat B (Nat.le_refl _) (by omega)

/-- Sum of r terms from index m. The shifts are all natural numbers. -/
def window (g : Nat → Int) (m : Nat) : Nat → Int
  | 0 => 0
  | r+1 => window g m r + g (m+r)

theorem window_slide (g : Nat → Int) (m r : Nat) :
    window g (m+1) r - window g m r = g (m+r) - g m := by
  induction r with
  | zero => simp [window]
  | succ r ih =>
    rw [window, window, show m+1+r = m+(r+1) by omega]
    omega

/-- A bounded-above convex sequence is eventually affine separately
in every residue class. The onset is uniform across the classes. -/
theorem boundedConvex (g : Nat → Int) (B L : Nat)
    (nonpos : ∀ m, B ≤ m → g m ≤ 0)
    (conv : ∀ m, B ≤ m → diff g L m ≤ diff g L (m+L)) :
    ∃ M, B ≤ M ∧ Stable g M L := by
  have neg (m : Nat) (hm : B ≤ m) : diff g L m ≤ 0 :=
    noRise g m L 0 (fun i => nonpos _ (by omega)) (fun i => conv _ (by omega))
  let w := fun m => window (diff g L) m L
  have hi (m : Nat) (hm : B ≤ m) : w m ≤ 0 := by
    have aux (r : Nat) : window (diff g L) m r ≤ 0 := by
      induction r with
      | zero => exact Int.le_refl _
      | succ r ih =>
        rw [window]
        have hz := neg (m+r) (by omega)
        omega
    exact aux L
  have identity (m : Nat) : w (m+1) - w m = diff g L (m+L) - diff g L m :=
    window_slide (diff g L) m L
  have up (m : Nat) (hm : B ≤ m) : w m ≤ w (m+1) := by
    have hs := identity m
    have hc := conv m hm
    omega
  obtain ⟨M, hM, h⟩ := constantTail w B hi up
  refine ⟨M, hM, ?_⟩
  intro m hm
  have h₁ := h m hm
  have h₂ := h (m+1) (by omega)
  have he := identity m
  omega

/-- Subtracting a line preserves the discrete second difference. -/
theorem normalized_diff (f : Nat → Int) (c : Int) (L m : Nat) :
    diff (fun i => f i - c * (i : Int)) L m = diff f L m - c * (L : Int) := by
  dsimp only [diff]
  rw [Int.natCast_add, Int.mul_add]
  omega

theorem ofLinearBound (f : Nat → Int) (c : Int) (B L : Nat)
    (major : ∀ m, B ≤ m → f m ≤ c * (m : Int))
    (conv : ∀ m, B ≤ m → diff f L m ≤ diff f L (m+L)) :
    ∃ M, B ≤ M ∧ Stable f M L := by
  let g := fun i : Nat => f i - c * (i : Int)
  have nonpos (m : Nat) (hm : B ≤ m) : g m ≤ 0 := by
    have hu := major m hm
    dsimp [g]
    omega
  have convex (m : Nat) (hm : B ≤ m) : diff g L m ≤ diff g L (m+L) := by
    dsimp [g]
    rw [normalized_diff, normalized_diff]
    have h := conv m hm
    omega
  obtain ⟨M, hM, h⟩ := boundedConvex g B L nonpos convex
  refine ⟨M,hM,?_⟩
  intro m hm
  have eq := h m hm
  dsimp [g] at eq
  rw [normalized_diff, normalized_diff] at eq
  omega

theorem increment {f : Nat → Int} {B L : Nat} (h : Stable f B L)
    (m : Nat) (hm : B ≤ m) (k : Nat) :
    f (m+L*k) = f m + (k : Int) * diff f L m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have same := Cycles.multiples (diff f L) B L h k m hm
    rw [Nat.mul_succ, ← Nat.add_assoc, show ((k+1 : Nat) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    unfold diff at *
    omega

theorem stable_multiple {f : Nat → Int} {B L : Nat} (h : Stable f B L) (k : Nat) :
    Stable f B (L*k) := by
  intro m hm
  have eq := increment h m hm k
  have nextEq := increment h (m+L*k) (by omega) k
  have same := Cycles.multiples (diff f L) B L h k m hm
  rw [same] at nextEq
  unfold diff at *
  omega

theorem common {f g : Nat → Int} {A B L P : Nat}
    (h : Stable f A L) (t : Stable g B P) :
    Stable (fun i => f i - g i) (max A B) (L*P) := by
  have hf := stable_multiple h P
  have hg := stable_multiple t L
  rw [Nat.mul_comm P L] at hg
  intro m hm
  have e := hf m (by omega)
  have d := hg m (by omega)
  dsimp only [diff] at e d ⊢
  omega

/-- An arbitrary scaled residual inherits affine behaviour. -/
def residual (f : Nat → Int) (a b : Int) (m : Nat) := b * f m - a * (m : Int)

theorem residual_stable {f : Nat → Int} {B L : Nat} (h : Stable f B L)
    (a b : Int) : Stable (residual f a b) B L := by
  intro m hm
  have eq : diff (residual f a b) L (m+L) = b * diff f L (m+L) - a * (L : Int) := by
    unfold diff residual
    rw [Int.natCast_add (m+L) L, Int.mul_add a, Int.mul_sub b]
    omega
  have other : diff (residual f a b) L m = b * diff f L m - a * (L : Int) := by
    unfold diff residual
    rw [Int.natCast_add m L, Int.mul_add a, Int.mul_sub b]
    omega
  rw [eq, other, h m hm]

/-- Two-sided boundedness of the *gap* alone forces zero drift.
No bound on either separate colour maximum is needed here. -/
theorem stable_bounded_odd {f : Nat → Int} {B L : Nat} (h : Stable f B L)
    (ev : L % 2 = 0) (C : Int)
    (bound : ∀ m, B ≤ m → m % 2 = 1 → -C ≤ f m ∧ f m ≤ C) :
    Cycles.OddFrom f B L := by
  intro m hm odd
  have valid (i : Nat) : (m+L*i) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, ev, odd]
    simp
  have e := noRise f m L C (fun i => (bound _ (by omega) (valid i)).2)
    (fun i => Int.le_of_eq (h _ (by omega)).symm)
  have d := noRise (fun k => -f k) m L C
    (fun i => by
      have hi := (bound _ (by omega) (valid i)).1
      change -f (m+L*i) ≤ C
      omega)
    (fun i => by
      have eq := h (m+L*i) (by omega)
      dsimp only [diff] at eq ⊢
      omega)
  dsimp only [diff] at e d
  omega

end Strip.Affine
