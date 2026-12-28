import Strip.Ledger

/-!
# A repeatable three-row accounting block

The local records use pin counts alone. This construction checks ledger
compatibility and the cost of concatenation. It gives no assertion
about colourability or about coverage of arbitrary minimal boards.
-/

namespace Strip.LoanBlock

open Grid Ledger

/-- The same loan of one unit enters and leaves each three-row block. -/
def seam : Cut := ⟨1, 0, 17, 0, 1, 0, 1⟩
def bridge : Cut := ⟨1, 0, 0, 0, 0, 0, 0⟩
def rise : Cut := ⟨1, 17, 0, 1, 0, 1, 0⟩

def first (p : Pins 18) : Row := ⟨p, seam, bridge, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
def second (p : Pins 18) : Row := ⟨p, bridge, rise, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
def third (p : Pins 18) : Row := ⟨p, rise, seam, 18, 0, 2, 17, 0, 1, 0, 2, 0, 2⟩

variable {a b z : Pins 18} {w : List (Pins 18)} {d : Cut} {e : Int} {c k : Nat}

private theorem fitFirst (ha : pinCount a = 17) : Fits (first a) := by
  refine ⟨?_, rfl, ?_, Nat.le_refl _, fun _ => rfl⟩
  · change 1 + 0 + pinCount a = 18
    rw [ha]
  · change 1 + 17 + 0 = pinCount a + 0 + 1 + 0
    rw [ha]

private theorem fitSecond (hb : pinCount b = 17) : Fits (second b) := by
  refine ⟨?_, rfl, ?_, Nat.le_refl _, fun _ => rfl⟩
  · change 1 + 0 + pinCount b = 18
    rw [hb]
  · change 1 + 0 + 17 = pinCount b + 0 + 0 + 1
    rw [hb]

private theorem fitThird (hz : pinCount z = 0) : Fits (third z) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · change 18 + 0 + pinCount z = 18
    rw [hz]
  · change 0 + 0 + 0 = pinCount z + 0 + 0 + 0
    rw [hz]
  · change 1 ≤ 17
    decide
  · change 1 = 0 → 17 = 0
    decide

/-- The first two rows each receive one unit. The last row pays two.
The cost sequence is 1, 1, 4 and every net balance is exactly two. -/
theorem balances (a b z : Pins 18) :
    (first a).net = 2 ∧ (second b).net = 2 ∧ (third z).net = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Prepending one block leaves the Euler sum and pair count unchanged. -/
theorem prepend (ha : pinCount a = 17) (hb : pinCount b = 17) (hz : pinCount z = 0)
    (rest : Account seam w d e c k) :
    Account seam (a :: b :: z :: w) d e (6+c) k := by
  have l₁ : Lends (first a) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have l₂ : Lends (second b) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have l₃ : Lends (third z) := by
    apply Or.inl
    change 0 < 1 ∧ 2*1 = 2+0 ∧ 2 ≤ 2 ∧ 0+2 ≤ 1+1 ∧ 2 ≤ 2+2*0
    decide
  have m₁ : Middle (first a) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl (show 0 < 1 by decide))⟩)))
  have m₂ : Middle (second b) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl (show 0 < 1 by decide))⟩)))
  have m₃ : Middle (third z) := Or.inl (show 0 < 1 by decide)
  have tail := Account.single (third z) (fitThird hz) l₃ m₃ rest
  have mid := Account.single (second b) (fitSecond hb) l₂ m₂ tail
  have allRows := Account.single (first a) (fitFirst ha) l₁ m₁ mid
  change Account seam (a :: b :: z :: w) d (0+(0+(0+e))) (1+(1+(4+c))) k at allRows
  rw [show (0+(0+(0+e))) = e by omega, show 1+(1+(4+c)) = 6+c by omega] at allRows
  exact allRows

theorem block (ha : pinCount a = 17) (hb : pinCount b = 17) (hz : pinCount z = 0) :
    Account seam [a,b,z] seam 0 6 0 :=
  prepend ha hb hz (Account.nil seam)

/-- The suffix may end at any cut. Zero copies preserve the suffix verbatim. -/
theorem iterate (ha : pinCount a = 17) (hb : pinCount b = 17) (hz : pinCount z = 0)
    (rest : Account seam w d e c k) (t : Nat) :
    Account seam (Strip.Return.copies [a,b,z] t ++ w) d e (6*t+c) k := by
  induction t with
  | zero =>
    rw [show 6*0+c = c by omega]
    exact rest
  | succ t ih =>
    rw [show 6*(t+1)+c = 6+(6*t+c) by omega]
    exact prepend ha hb hz ih

end Strip.LoanBlock
