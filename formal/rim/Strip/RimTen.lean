import Strip.EndTen
namespace Strip.RimTen
open CornerCost CornerGrid CornerSharp FeeWords Grid Prune RowLedger Incidence EndTen

set_option maxHeartbeats 0
set_option maxRecDepth 65000

def six (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ four a b ps) ∨
    (a i j = true ∧ five a b ps) ∨ six a b ps

def straight (x : Bits) (i : Nat) := (columns fun j =>
  x i j = true → (x (i-1) j = true ∨ x (i+1) j = true) →
  x i (j-1) = false ∧ x i (j+1) = false) → flat x i

def allRows := [1,2,3,4,5,6,7,8,9,10]

def budget (a b : Bits) :=
  (¬ four a b (part allRows west) ∧ ¬ six a b (part allRows east)) ∨
  (¬ five a b (part allRows west) ∧ ¬ five a b (part allRows east)) ∨
  (¬ six a b (part allRows west) ∧ ¬ four a b (part allRows east))

def Sharp := ∀ x a b : Bits,
    layout x a b → straight x 5 → straight x 8 → budget a b →
    x 1 2 = true ∧ x 1 5 = true ∧ x 1 8 = true ∧
    x 1 11 = true ∧ x 1 14 = true ∧ x 1 17 = true

end Strip.RimTen
