import Strip.SeventyThree

/-!
# Arithmetic limit of the cut-free estimate

This is a witness for numerical inequalities only. It neither constructs
a board nor asserts existence of a critical tree. Every interior group
has charge at least two. Excluding the two groups nearest each end,
give all other groups charge three. This pays each local request with
the standard-row indicator identically zero, with exact equality in
the incidence budget at p = 11m + 4. Each of the ten heights therefore
still admits an above-target count at the level of these inequalities.
-/
namespace Strip.PackLimit
open PackSum TwoSmall

def charge (m i : Nat) := if 3 ≤ i ∧ i+4 ≤ m then 3 else 2

theorem localPay (m : Nat) :
    (∀ i, 2 ≤ charge m i) ∧
    (∀ i, 2 ≤ i → i+4 < m →
      good (fun j => charge m j - 2) (fun _ => 0) i) := by
  constructor
  · intro i; unfold charge; split <;> omega
  intro i lo hi
  have c : charge m (i+1) = 3 := if_pos ⟨by omega,by omega⟩
  simp only [good,offer]
  rw [c]
  omega

private theorem central (m n : Nat) (fit : n+6 ≤ m) :
    total (charge m) 3 n = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,ih (by omega),show charge m (3+n) = 3 from if_pos ⟨by omega,by omega⟩]
    omega

theorem budget (m : Nat) (big : 7 ≤ m) :
    3*(11*m+4) + total (charge m) 1 (m-2) = 2*(m*18)+2 := by
  have a : charge m 1 = 2 := if_neg (by omega)
  have b : charge m 2 = 2 := if_neg (by omega)
  have c : charge m (3+(m-6)) = 2 := if_neg (by omega)
  have d : charge m (3+(m-6+1)) = 2 := if_neg (by omega)
  rw [show m-2=m-6+1+1+1+1 by omega,front,front,last,last]
  change 3*(11*m+4) + (charge m 1 + (charge m 2 +
    (total (charge m) 3 (m-6) + charge m (3+(m-6)) + charge m (3+(m-6+1))))) = _
  rw [a,b,c,d,central _ _ (by omega)]
  omega

theorem intervals (m p : Nat) (high : 5 ≤ m) :
    (∀ a n : Nat, 2 ≤ a → a+n+2 ≤ m → n+3*p ≤ 34*m+8) ↔ p ≤ 11*m+4 := by
  constructor
  · intro h
    have bound := h 2 (m-4) (by decide) (by omega)
    omega
  · intro le a n low top; omega

theorem inventory :
    Ten.remaining.all (fun m => decide
      (target m < 11*m+4 ∧ 11*m+4 ≤ SeventyThree.ceiling m)) = true ∧
    (Ten.remaining.map fun m => 11*m+4 - target m) = [5,13,3,11,1,9,7,5,3,1] ∧
    (Ten.remaining.map fun m => 11*m+4 - target m).sum = 58 := by
  decide +kernel

end Strip.PackLimit
