import Strip.SixWindow

/-!
# The end window at width eighteen

The window reads a twelfth row but counts only the first eleven rows.
Column indices start at one. Columns zero and nineteen are padding.
Only the five-cell obstructions, open squares, payments and one tree
edge across the middle cut are hypotheses of the Boolean calculation.
-/
namespace Strip.CrossWindow
open CornerCost SixWindow ForkWindow

def ys : List Nat := [1,2,3,4,5,6,7,8,9,10,11]
def xs : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
def points : List Point := ys.flatMap fun i => xs.map fun j => (i,j)
def west : List Point := cells
def east : List Point := axis.flatMap fun i => axis.map fun j => (i,19-j)
def flag (f : Point → Nat) (k : Nat) : Bits := fun i j => decide (k ≤ f (i,j))

structure Local (x : Bits) (f : Point → Nat) : Prop where
  left : x 1 1 = false
  right : x 1 18 = false
  top : ∀ j, 1 ≤ j → j ≤ 18 → x 0 j = false
  sides : ∀ i, 1 ≤ i → i ≤ 12 → x i 0 = false ∧ x i 19 = false
  square : ∀ i j, 1 ≤ i → i ≤ 11 → 1 ≤ j → j ≤ 17 →
    x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false
  fee : ∀ i j, 1 ≤ i → i ≤ 11 → 1 ≤ j → j ≤ 18 →
    rule (decide (i=1 ∨ j=1 ∨ j=18)) (x i j) (flag f 1 i j) (flag f 2 i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1))
  across : ∀ j, 1 ≤ j → j ≤ 14 → prohibit x j
  downL : ∀ j, 1 ≤ j → j ≤ 5 → prohibit (fun i k => x k i) j
  downR : ∀ j, 1 ≤ j → j ≤ 5 → prohibit (fun i k => x k (19-i)) j
  cross : ∃ i, 1 ≤ i ∧ i ≤ 8 ∧ x i 9 = true ∧ x i 10 = true
  westPay : 6 ≤ (west.map f).sum
  eastPay : 6 ≤ (east.map f).sum

end Strip.CrossWindow
