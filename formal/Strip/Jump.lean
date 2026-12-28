import Strip.Drift

/-!
# A one-sided sublinear test and a witness for unequal slopes

Put J(m) = f(m+2) - f(m). Only the positive part of J is tested on
the odd heights. Given a positive even stride L for eventual affinity,
the single eventual inequality (L+1) J(m) ≤ m already suffices.
When no common slope exists, a positive integral drift of J occurs on
an odd progression starting in the first complete stable window.
-/

namespace Strip.Jump

open Affine Drift

/-- The positive part of the odd jump is sublinear. -/
def UpperSmall (f : Nat → Int) : Prop :=
  ∀ s : Int, 0 < s → ∃ N : Nat, ∀ m : Nat, N ≤ m → m%2 = 1 →
    s * diff f 2 m ≤ (m : Int)

variable {f : Nat → Int} {B L : Nat}

/-- Differences of strides 2 and L commute. -/
theorem exchange (f : Nat → Int) (L m : Nat) :
    diff (diff f 2) L m = diff f L (m+2) - diff f L m := by
  dsimp only [diff]
  rw [show m+L+2 = m+2+L by omega]
  omega

theorem stable_jump (h : Stable f B L) : Stable (diff f 2) B L := by
  intro m hm
  rw [exchange, exchange, show m+L+2 = m+2+L by omega,
      h (m+2) (by omega), h m hm]

/-- If J never gains over a full stride, the cyclic inequalities for
the stride increments force all odd classes to have the same slope. -/
theorem of_nonrise (h : Stable f B L) (pos : 0 < L) (even : L%2 = 0)
    (bound : ∀ m, B ≤ m → m%2 = 1 → diff (diff f 2) L m ≤ 0) :
    HasSlope f := by
  have dec (m : Nat) (hm : B ≤ m) (odd : m%2 = 1) :
      diff f L (m+2) ≤ diff f L m := by
    have d := bound m hm odd
    rw [exchange] at d
    omega
  have p : Cycles.OddFrom (diff f 2) B L := by
    intro m hm odd
    have e := exchange f L m
    rw [Drift.same h pos even dec m hm odd] at e
    change diff f 2 (m+L) - diff f 2 m = _ at e
    omega
  obtain ⟨C, bnd⟩ := tail_bound (tail_of_period pos even p)
  exact Drift.construct h pos even ⟨C, B, fun m _ odd => (bnd m odd).2⟩

/-- Subtracting the height from (L+1) J bounds an affine sequence
above. Its stride increment is nonpositive, so the integral stride
increment of J is at most L/(L+1) and hence at most zero. -/
theorem of_threshold (h : Stable f B L) (pos : 0 < L) (even : L%2 = 0)
    (N : Nat) (bound : ∀ m : Nat, N ≤ m → m%2 = 1 →
      ((L : Int) + 1) * diff f 2 m ≤ (m : Int)) : HasSlope f := by
  have tail : Stable f (max B N) L := fun m hm => h m (by omega)
  apply of_nonrise tail pos even
  intro m hm odd
  let s := (L : Int) + 1
  let g := residual (diff f 2) 1 s
  have st := residual_stable (stable_jump h) 1 s
  have up (i : Nat) : g (m+L*i) ≤ 0 := by
    have ho : (m+L*i)%2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, even, odd]
      simp
    have hi := bound (m+L*i) (by omega) ho
    dsimp only [g, residual, s]
    rw [Int.one_mul]
    omega
  have d := noRise g m L 0 up
    (fun i => Int.le_of_eq (st (m+L*i) (by omega)).symm)
  have le : s * diff (diff f 2) L m ≤ (L : Int) := by
    change g (m+L) - g m ≤ 0 at d
    dsimp only [g, residual] at d
    rw [Int.natCast_add, Int.one_mul, Int.one_mul] at d
    change s * (diff f 2 (m+L) - diff f 2 m) ≤ (L : Int)
    rw [Int.mul_sub]
    omega
  by_cases low : diff (diff f 2) L m ≤ 0
  · exact low
  · have mul := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ diff (diff f 2) L m by omega) (show 0 ≤ s by unfold s; omega)
    rw [Int.mul_one] at mul
    have eq : s = (L : Int) + 1 := rfl
    omega

theorem criterion (h : Stable f B L) (pos : 0 < L) (even : L%2 = 0) :
    UpperSmall f ↔ HasSlope f := by
  constructor
  · intro small
    obtain ⟨N, bound⟩ := small ((L : Int) + 1) (by omega)
    exact of_threshold h pos even N bound
  · intro slope s hs
    obtain ⟨C, N, bound⟩ := Drift.converse slope
    refine ⟨max N (s*C).toNat, ?_⟩
    intro m hm odd
    have le := Int.mul_le_mul_of_nonneg_left (bound m (by omega) odd) (Int.le_of_lt hs)
    change s * (f (m+2) - f m) ≤ (m : Int)
    omega

/-- Failure has a finite witness once B and L are certified. The
witness gives an exact progression of linearly growing jumps. -/
theorem positive_ray (h : Stable f B L) (pos : 0 < L) (even : L%2 = 0)
    (failure : ¬ HasSlope f) :
    ∃ (m : Nat) (u : Int), B ≤ m ∧ m < B+L ∧ m%2 = 1 ∧ 1 ≤ u ∧
      ∀ k : Nat, diff f 2 (m+L*k) = diff f 2 m + (k : Int) * u := by
  have st := stable_jump h
  by_cases witness : ∃ m : Nat, B ≤ m ∧ m < B+L ∧ m%2 = 1 ∧ 1 ≤ diff (diff f 2) L m
  · obtain ⟨m, lo, hi, odd, u⟩ := witness
    exact ⟨m, diff (diff f 2) L m, lo, hi, odd, u, increment st m lo⟩
  · apply False.elim
    apply failure
    apply of_nonrise h pos even
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm odd
      by_cases small : m < B+L
      · by_cases nonpos : diff (diff f 2) L m ≤ 0
        · exact nonpos
        · exact False.elim (witness ⟨m, hm, small, odd, by omega⟩)
      · have eq := st (m-L) (by omega)
        rw [show m-L+L = m by omega] at eq
        rw [eq]
        exact ih (m-L) (by omega) (by omega) (by omega)

theorem gap_criterion (n : Nat) (hn : 0 < n) :
    UpperSmall (gap n) ↔ HasSlope (gap n) := by
  obtain ⟨_, _, pos, even, h⟩ := gap_affine n hn
  exact criterion h pos even

theorem maximum_criterion (n j : Nat) (hn : 0 < n) (hj : 0 < j) :
    UpperSmall (heightMax n j) ↔ HasSlope (heightMax n j) := by
  obtain ⟨_, _, pos, even, h⟩ := eventual_affine n j hn hj
  exact criterion h pos even

end Strip.Jump
