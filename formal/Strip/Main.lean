import Strip.Pump
import Strip.Affine
import Strip.Concrete

/-!
# From framed rectangular grids to eventual affine formulas

The first two results use no rate or optimization certificates. To obtain
a *single* slope on the odd heights, it is enough to know the proposed
slope is asymptotically correct for the gap. All hypotheses concerning
the external numerical formulas are parameters, never added assumptions.
-/

namespace Strip

noncomputable def heightMax (n j m : Nat) : Int := Grid.optimum n j m

noncomputable def gap (n m : Nat) : Int := heightMax n 3 m - heightMax n 2 m

/-- For every positive width and every positive budget the actual
maximum is eventually affine in each residue class. Includes even m. -/
theorem eventual_affine (n j : Nat) (hn : 0 < n) (hj : 0 < j) :
    ∃ B L : Nat, 0 < L ∧ L % 2 = 0 ∧ Affine.Stable (heightMax n j) B L := by
  obtain ⟨L, B, pos, ev, conv⟩ := Pump.convex n j hn hj
  have major (m : Nat) (hm : B+1 ≤ m) : heightMax n j m ≤ (n : Int) * m := by
    obtain ⟨w, len, _, e⟩ := (Grid.optimum_spec n j m hn hj (by omega)).1
    have h := Grid.countWord_le w
    rw [len, e] at h
    have cast := Int.ofNat_le.mpr h
    rw [Int.ofNat_mul] at cast
    exact cast
  have convex (m : Nat) (hm : B+1 ≤ m) :
      Affine.diff (heightMax n j) L m ≤ Affine.diff (heightMax n j) L (m+L) := by
    have h := conv m (by omega)
    unfold Affine.diff heightMax
    omega
  obtain ⟨M, _, h⟩ := Affine.ofLinearBound (heightMax n j) n (B+1) L major convex
  exact ⟨M, L, pos, ev, h⟩

theorem gap_affine (n : Nat) (hn : 0 < n) :
    ∃ B L : Nat, 0 < L ∧ L % 2 = 0 ∧ Affine.Stable (gap n) B L := by
  obtain ⟨A, L, hl, el, f⟩ := eventual_affine n 3 hn (by decide)
  obtain ⟨B, P, hp, _, g⟩ := eventual_affine n 2 hn (by decide)
  refine ⟨max A B, L*P, Nat.mul_pos hl hp, ?_, Affine.common f g⟩
  rw [Nat.mul_mod, el]
  simp

/-- The formula along each progression uses two actual consecutive
samples at stride L. There is no assumed common drift. -/
theorem gap_progressions (n : Nat) (hn : 0 < n) :
    ∃ B L : Nat, 0 < L ∧ L % 2 = 0 ∧ ∀ m, B ≤ m → ∀ k : Nat,
      gap n (m+L*k) = gap n m + (k : Int) * (gap n (m+L) - gap n m) := by
  obtain ⟨B, L, pos, even, st⟩ := gap_affine n hn
  exact ⟨B, L, pos, even, fun m hm k => Affine.increment st m hm k⟩

/-- An integer version of f(m) = o(m) along the odd heights.
Taking positive integral reciprocal tolerances suffices. -/
def SmallOdd (f : Nat → Int) : Prop :=
  ∀ s : Int, 0 < s → ∃ N : Nat, ∀ m : Nat, N ≤ m → m % 2 = 1 →
    -(m : Int) ≤ s * f m ∧ s * f m ≤ (m : Int)

/-- An unbounded nonzero integral drift has absolute value at least one.
Testing the reciprocal tolerance 1/(L+1) excludes that drift. -/
theorem small_period {f : Nat → Int} {B L : Nat} (st : Affine.Stable f B L)
    (ev : L % 2 = 0) (small : SmallOdd f) :
    ∃ N : Nat, Cycles.OddFrom f N L := by
  let s := (L : Int) + 1
  have pos : 0 < s := by dsimp [s]; omega
  obtain ⟨N, bound⟩ := small s pos
  refine ⟨max B N, ?_⟩
  intro m hm odd
  have estimate (a : Int) (ha : a = s ∨ a = -s) :
      a * (f (m+L) - f m) ≤ (L : Int) := by
    let g := Affine.residual f 1 a
    have mono := Affine.residual_stable st 1 a
    have up (i : Nat) : g (m+L*i) ≤ 0 := by
      have ho : (m+L*i) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, ev, odd]
        simp
      have hu := bound (m+L*i) (by omega) ho
      dsimp [g, Affine.residual]
      rcases ha with h | h
      · rw [h, Int.one_mul]
        omega
      · rw [h, Int.neg_mul, Int.one_mul]
        omega
    have d := Affine.noRise g m L 0 up
      (fun i => Int.le_of_eq (mono (m+L*i) (by omega)).symm)
    unfold Affine.diff at d
    dsimp [g, Affine.residual] at d
    rw [Int.ofNat_add m L, Int.one_mul, Int.one_mul] at d
    rw [Int.mul_sub]
    omega
  have a := estimate s (Or.inl rfl)
  have b := estimate (-s) (Or.inr rfl)
  rw [Int.neg_mul] at b
  have squeeze (z : Int) (le : s*z ≤ (L : Int)) : z ≤ 0 := by
    by_cases hz : z ≤ 0
    · exact hz
    · have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.le_of_lt pos)
      rw [Int.mul_one] at h
      have eq : s = (L : Int) + 1 := rfl
      omega
  have hi := squeeze _ a
  have lo := squeeze (-(f (m+L) - f m)) (by rw [Int.mul_neg]; exact b)
  omega

/-- Exact classification of every permissible onset and period. -/
def Tail (f : Nat → Int) : Prop :=
  ∃ M P : Nat, 3 ≤ M ∧ M % 2 = 1 ∧ 0 < P ∧ P % 2 = 0 ∧
    ∀ B t : Nat, 3 ≤ B → B % 2 = 1 → 0 < t → t % 2 = 0 →
      (Cycles.OddFrom f B t ↔ M ≤ B ∧ P ∣ t)

theorem tail_of_period {f : Nat → Int} {B L : Nat} (pos : 0 < L)
    (ev : L % 2 = 0) (h : Cycles.OddFrom f B L) : Tail f := by
  apply Cycles.canonical_odd
  refine ⟨B, L/2, by omega, ?_⟩
  intro i hi
  rw [show 2*(i+L/2)+3 = 2*i+3+L by omega]
  exact h _ (by omega) (by omega)

/-- Only the odd-height rate of the gap itself is needed.
For b > 0 this is the statement that the limiting slope is a/b. -/
theorem grid_periodic (n : Nat) (hn : 0 < n) (a b : Int)
    (est : SmallOdd (Affine.residual (gap n) a b)) :
    Tail (Affine.residual (gap n) a b) := by
  obtain ⟨B, L, pos, ev, h⟩ := gap_affine n hn
  obtain ⟨N, per⟩ := small_period (Affine.residual_stable h a b) ev est
  exact tail_of_period pos ev per

/-- The stronger bounded-error input of the previous strip results. -/
theorem grid_bounded (n : Nat) (hn : 0 < n) (a b : Int)
    (est : ∃ C : Int, ∃ N : Nat, ∀ m, N ≤ m → m % 2 = 1 →
      -C ≤ Affine.residual (gap n) a b m ∧ Affine.residual (gap n) a b m ≤ C) :
    Tail (Affine.residual (gap n) a b) := by
  obtain ⟨C, N, bound⟩ := est
  obtain ⟨B, L, pos, ev, h⟩ := gap_affine n hn
  have st : Affine.Stable (Affine.residual (gap n) a b) (max N B) L :=
    fun m hm => Affine.residual_stable h a b m (by omega)
  have per := Affine.stable_bounded_odd st ev C (fun m hm => bound m (by omega))
  exact tail_of_period pos ev per

theorem grid_no_common_period (T : Nat) (pos : 0 < T) (ev : T % 2 = 0)
    (all : ∀ t : Nat, ∃ B, Cycles.OddFrom (Cycles.widthError t (gap (6*t+5))) B T) :
    False :=
  Cycles.no_common_gap_period (fun t => gap (6*t+5)) T pos ev all

/-- The combinatorial equality remains an explicit separate obligation. -/
theorem concrete_transfer {n : Nat} {f : Nat → Int} {a b M P G : Nat}
    (entry : Concrete.ClosedForm n f a b M P G)
    (formula : ∀ m : Nat, 3 ≤ m → m % 2 = 1 → gap n m = f m) :
    Concrete.Profile (gap n) a b M P G :=
  (Concrete.allProfiles entry).transfer formula

end Strip
