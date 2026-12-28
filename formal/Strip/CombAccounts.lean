import Strip.LoanBlock
import Strip.Blocks

/-!
# Complete accounts on all three unflipped horizontal combs

The words here are the very lists in Blocks. Their pin counts, direction
counts, cut compatibility and local loans are checked in this module.
The proofs of minimality live in Combs. Constructing accounts on this
family alone does not supply Ledger.Coverage on arbitrary minimal words.
-/

namespace Strip.CombAccounts

open Grid Ledger LoanBlock Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- The parameter t counts the copies left over after using the first one. -/
def word0 (t : Nat) : List (Pins 18) :=
  comb18r0.a ++ (Return.copies comb18r0.d (t+1) ++ comb18r0.z)

def word1 (t : Nat) : List (Pins 18) :=
  comb18r1.a ++ (Return.copies comb18r1.d (t+1) ++ comb18r1.z)

def word2 (t : Nat) : List (Pins 18) :=
  comb18r2.a ++ (Return.copies comb18r2.d (t+1) ++ comb18r2.z)

-- Each cut names both the output of one row and the input of the next.
private def cutA : Cut := ⟨0, 18, 0, 0, 0, 0, 0⟩
private def cutB : Cut := ⟨0, 2, 0, 0, 0, 0, 0⟩
private def cutC : Cut := ⟨2, 0, 0, 0, 0, 0, 0⟩
private def cutD : Cut := ⟨2, 16, 0, 2, 0, 0, 0⟩
private def cutH : Cut := ⟨0, 0, 18, 0, 0, 0, 0⟩

-- The A B and C D E F initial parts both end at the same loan seam.
private def rowA : Row := ⟨ThreeRows.pins 3145371168322251, blank, cutA, 0,0,0,0,0,0,0,0,0,0⟩
private def rowB : Row := ⟨ThreeRows.pins 0, cutA, seam, 18,0,2,17,0,1,0,2,0,1⟩
private def rowC : Row := ⟨ThreeRows.pins 6755399441055745, blank, cutB, 0,16,0,0,0,0,0,0,0,0⟩
private def rowD : Row := ⟨ThreeRows.pins 281474976710680, cutB, cutC, 2,14,2,0,2,0,0,0,0,0⟩
private def rowE : Row := ⟨ThreeRows.pins 893571354637000, cutC, cutD, 2,0,2,0,2,0,0,0,0,0⟩
private def rowF : Row := ⟨ThreeRows.pins 0, cutD, seam, 18,0,2,17,0,1,0,2,0,3⟩

-- G H I use the already verified repeating records. G H also start each suffix.
private def rowG : Row := first (ThreeRows.pins 393171396040281)
private def rowH : Row := second (ThreeRows.pins 893571354637003)
private def rowI : Row := third (ThreeRows.pins 0)
private def rowJ : Row := ⟨ThreeRows.pins 0, rise, cutH, 18,0,2,17,0,1,0,2,0,1⟩
private def rowK : Row := ⟨ThreeRows.pins 7148570837096025, cutH, blank, 0,0,0,0,0,0,0,0,0,0⟩
private def rowL : Row := ⟨ThreeRows.pins 0, blank, blank, 0,18,0,0,0,0,0,0,0,0⟩

-- Every closed record is checked directly, including its encoded pin row.

private theorem okA : Fits rowA ∧ Lends rowA := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okB : Fits rowB ∧ Lends rowB := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okC : Fits rowC ∧ Lends rowC := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okD : Fits rowD ∧ Lends rowD := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okE : Fits rowE ∧ Lends rowE := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okF : Fits rowF ∧ Lends rowF := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okG : Fits rowG ∧ Lends rowG := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okH : Fits rowH ∧ Lends rowH := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okJ : Fits rowJ ∧ Lends rowJ := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okK : Fits rowK ∧ Lends rowK := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

private theorem okL : Fits rowL ∧ Lends rowL := by
  constructor
  · constructor <;> decide +kernel
  · unfold Lends
    decide +kernel

-- Only J contributes one to the Euler sum. If L is present, the last
-- pair becomes K L and J is a middle row with a horizontal run.
private theorem endJK : Account rise [rowJ.pins, rowK.pins] blank 1 3 1 :=
  Account.pair rowJ rowK rfl okJ.1 okK.1 okJ.2 okK.2
    (by unfold Ends; decide +kernel) (Account.nil blank)

private theorem endJKL : Account rise [rowJ.pins, rowK.pins, rowL.pins] blank 1 39 1 := by
  have kl := Account.pair rowK rowL rfl okK.1 okL.1 okK.2 okL.2
    (by unfold Ends; decide +kernel) (Account.nil blank)
  exact Account.single rowJ okJ.1 okJ.2 (Or.inl (show 0 < 1 by decide)) kl

-- Reading from the bottom, prepend G H once, then insert t copies
-- of G H I. The actual word after G H starts with (I G H)^t.
private theorem repeatTail {z : List (Pins 18)} {c : Nat}
    (last : Account rise z blank 1 c 1) (t : Nat) :
    Account seam (rowG.pins :: rowH.pins ::
      (Return.copies [rowI.pins, rowG.pins, rowH.pins] t ++ z)) blank 1 (6*t+(2+c)) 1 := by
  induction t with
  | zero =>
    have mg : Middle rowG :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl (show 0 < 1 by decide))⟩)))
    have mh : Middle rowH :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl (show 0 < 1 by decide))⟩)))
    have h := Account.single rowH okH.1 okH.2 mh last
    have gh := Account.single rowG okG.1 okG.2 mg h
    rw [show 6*0+(2+c) = 1+(1+c) by omega]
    exact gh
  | succ t ih =>
    have lifted := LoanBlock.prepend (a := rowG.pins) (b := rowH.pins) (z := rowI.pins)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ih
    rw [show 6*(t+1)+(2+c) = 6+(6*t+(2+c)) by omega]
    exact lifted

private theorem shortCap {w : List (Pins 18)} {c : Nat}
    (rest : Account seam w blank 1 c 1) :
    Account blank (rowA.pins :: rowB.pins :: w) blank 1 (3+c) 2 :=
  Account.pair rowA rowB rfl okA.1 okB.1 okA.2 okB.2
    (by unfold Ends; decide +kernel) rest

private theorem longCap {w : List (Pins 18)} {c : Nat}
    (rest : Account seam w blank 1 c 1) :
    Account blank (rowC.pins :: rowD.pins :: rowE.pins :: rowF.pins :: w)
      blank 1 (69+c) 2 := by
  have f := Account.single rowF okF.1 okF.2 (Or.inl (show 0 < 1 by decide)) rest
  have ef := Account.single rowE okE.1 okE.2 (Or.inr (Or.inr (Or.inl (Nat.le_refl 2)))) f
  rw [show 69+c = (32+30)+(2+(5+c)) by omega]
  exact Account.pair rowC rowD rfl okC.1 okD.1 okC.2 okD.2
    (by unfold Ends; decide +kernel) ef

/-- The two end pairs and all middle rows now have a common account.
The following three proofs check the literal pin lists by conversion. -/
theorem account0 (t : Nat) : Account blank (word0 t) blank 1 (6*t+8) 2 := by
  rw [show 6*t+8 = 3+(6*t+(2+3)) by omega]
  exact shortCap (repeatTail endJK t)

theorem account1 (t : Nat) : Account blank (word1 t) blank 1 (6*t+44) 2 := by
  rw [show 6*t+44 = 3+(6*t+(2+39)) by omega]
  exact shortCap (repeatTail endJKL t)

theorem account2 (t : Nat) : Account blank (word2 t) blank 1 (6*t+74) 2 := by
  rw [show 6*t+74 = 69+(6*t+(2+3)) by omega]
  exact longCap (repeatTail endJK t)

theorem certificate0 (t : Nat) : Certificate (word0 t) := ⟨_, account0 t⟩

theorem certificate1 (t : Nat) : Certificate (word1 t) := ⟨_, account1 t⟩

theorem certificate2 (t : Nat) : Certificate (word2 t) := ⟨_, account2 t⟩

/-- The first family attains the proposed ceiling as an identity of
pin counts. This does not bound other boards of the same height. -/
theorem tight0 (t : Nat) :
    3 * countWord (word0 t) = 34 * (word0 t).length + 6 := by
  have len : (word0 t).length = 6 + 3*t := by
    unfold word0
    rw [List.length_append, List.length_append, Wide.length_copies]
    change 1 + (3*(t+1) + 2) = 6 + 3*t
    omega
  have eq := (Ledger.total (account0 t)).2
  omega

end Strip.CombAccounts
