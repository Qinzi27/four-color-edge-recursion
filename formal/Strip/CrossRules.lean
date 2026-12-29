import Strip.CrossDefs

/-!
# Crossing the central edge near an end

Either a corner has at least eight payments, both have at least seven,
or the remaining region must pay at least the shortfall. This separates
the three small propositional refutations from the arithmetic ledger.
-/
namespace Strip.CrossWindow
open CornerCost SixWindow ForkWindow
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def sevenPaid (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ five a b ps) ∨ (a i j = true ∧ six a b ps) ∨ sevenPaid a b ps

def eightPaid (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ six a b ps) ∨ (a i j = true ∧ sevenPaid a b ps) ∨ eightPaid a b ps

def middle : List Point :=
  (axis.flatMap fun i => [(i,9),(i,10)]) ++
  ([9,10,11] : List Nat).flatMap fun i => xs.map fun j => (i,j)

def all11 (P : Nat → Prop) : Prop :=
  eight P ∧ P 9 ∧ P 10 ∧ P 11

def all14 (P : Nat → Prop) : Prop :=
  all11 P ∧ P 12 ∧ P 13 ∧ P 14

def all17 (P : Nat → Prop) : Prop :=
  all14 P ∧ P 15 ∧ P 16 ∧ P 17

def all18 (P : Nat → Prop) : Prop :=
  all17 P ∧ P 18

def crosses (x : Bits) : Prop :=
  (x 1 9 = true ∧ x 1 10 = true) ∨ (x 2 9 = true ∧ x 2 10 = true) ∨
  (x 3 9 = true ∧ x 3 10 = true) ∨ (x 4 9 = true ∧ x 4 10 = true) ∨
  (x 5 9 = true ∧ x 5 10 = true) ∨ (x 6 9 = true ∧ x 6 10 = true) ∨
  (x 7 9 = true ∧ x 7 10 = true) ∨ (x 8 9 = true ∧ x 8 10 = true)

def data (x a b : Bits) : Prop :=
  x 1 1 = false ∧ x 1 18 = false ∧
  all18 (fun j => x 0 j = false) ∧
  all11 (fun i => x i 0 = false ∧ x i 19 = false) ∧
  all11 (fun i => all17 (fun j =>
    x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false)) ∧
  all11 (fun i => all18 (fun j =>
    rule (decide (i=1 ∨ j=1 ∨ j=18)) (x i j) (a i j) (b i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)))) ∧
  all14 (prohibit x) ∧ side (fun i k => x k i) ∧ side (fun i k => x k (19-i)) ∧
  crosses x

end Strip.CrossWindow
