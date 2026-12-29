import Strip.Grid

/-!
# Selecting many dense rows beyond an arbitrary initial segment

If at most k rows after the first s carry more than b pins, they and
the first s rows can contribute at most (n-b)(k+s) above the baseline
b times the height. The proof constructs increasing prefix lengths for
the contrapositive. Each selected prefix ends in a dense row. No state
enumeration or assumption about the acceptance of the board is used.
-/

namespace Strip.DenseIndex

open Grid

variable {n : Nat} {w : List (Pins n)} {b s k i : Nat}

private def Hit (w : List (Pins n)) (b s i : Nat) : Prop :=
  s+1 ≤ i ∧ i ≤ w.length ∧ ∃ u p, w.take i = u ++ [p] ∧ b+1 ≤ pinCount p

private def Enough (w : List (Pins n)) (b s k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i ≤ k → Hit w b s (f i)) ∧
    ∀ i j, i < j → j ≤ k → f i < f j

private theorem lift (a : Pins n) (hit : Hit w b s i) {t : Nat} (skip : t ≤ s+1) :
    Hit (a :: w) b t (i+1) := by
  obtain ⟨lo,hi,u,p,eq,count⟩ := hit
  exact ⟨by omega, Nat.succ_le_succ hi, a :: u, p, by simp [eq], count⟩

private theorem shift (a : Pins n) (many : Enough w b s k) {t : Nat} (skip : t ≤ s+1) :
    Enough (a :: w) b t k := by
  obtain ⟨f,hits,inc⟩ := many
  exact ⟨fun i => f i + 1, fun i hi => lift a (hits i hi) skip,
    fun i j ij jk => Nat.succ_lt_succ (inc i j ij jk)⟩

private theorem first (a : Pins n) (dense : b+1 ≤ pinCount a) :
    Hit (a :: w) b 0 1 :=
  ⟨by decide, by simp, [], a, by simp, dense⟩

private theorem selectRows (w : List (Pins n)) (b d : Nat) (cap : n ≤ b+d)
    (s k : Nat) (high : b * w.length + d * (k+s) < countWord w) :
    Enough w b s k := by
  induction w generalizing s k with
  | nil => simp [countWord] at high
  | cons a w ih =>
    have total : countWord (a :: w) = pinCount a + countWord w := by simp [countWord]
    rw [List.length_cons, Nat.mul_succ, total] at high
    have bound := pinCount_le a
    cases s with
    | succ s =>
      rw [← Nat.add_assoc, Nat.mul_succ] at high
      exact shift a (ih s k (by omega)) (by omega)
    | zero =>
      by_cases small : pinCount a ≤ b
      · exact shift a (ih 0 k (by omega)) (by omega)
      have head : Hit (a :: w) b 0 1 := first a (by omega)
      cases k with
      | zero => exact ⟨fun _ => 1, fun _ _ => head, by intros; omega⟩
      | succ k =>
        rw [Nat.add_zero, Nat.mul_succ] at high
        obtain ⟨f,hits,inc⟩ := ih 0 k (by rw [Nat.add_zero]; omega)
        let g : Nat → Nat
          | 0 => 1
          | i+1 => f i + 1
        refine ⟨g, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact head
          | succ i => exact lift a (hits i (by omega)) (by omega)
        · intro i j ij jk
          cases j with
          | zero => omega
          | succ j =>
            cases i with
            | zero => exact Nat.succ_lt_succ (hits j (by omega)).1
            | succ i => exact Nat.succ_lt_succ (inc i j (by omega) (by omega))

/-- With width 18 and threshold 12, each exceptional row adds at most 7
pins above 11. Skip the first 25 rows and select 6M+1 dense endpoints. -/
theorem dense (w : List (Pins 18)) (M : Nat)
    (h : 11*w.length + 7*(6*M+25) < countWord w) :
    ∃ indices : Nat → Nat,
      (∀ i, i ≤ 6*M → 26 ≤ indices i ∧ indices i ≤ w.length ∧
        ∃ u p, w.take (indices i) = u ++ [p] ∧ 12 ≤ pinCount p) ∧
      (∀ i j, i < j → j ≤ 6*M → indices i < indices j) :=
  selectRows w 11 7 (by decide) 25 (6*M) h

/-- Permit an arbitrary protected prefix and an arbitrary sample count. -/
theorem after (w : List (Pins 18)) (s k : Nat)
    (h : 11*w.length + 7*(k+s) < countWord w) :
    ∃ indices : Nat → Nat,
      (∀ i, i ≤ k → s+1 ≤ indices i ∧ indices i ≤ w.length ∧
        ∃ u p, w.take (indices i) = u ++ [p] ∧ 12 ≤ pinCount p) ∧
      ∀ i j, i < j → j ≤ k → indices i < indices j :=
  selectRows w 11 7 (by decide) s k h

end Strip.DenseIndex
