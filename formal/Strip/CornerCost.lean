import Strip.PropTrace

/-!
# An open eight by eight corner

Rows and columns start at one. The artificial row zero and column zero
cannot contain a tree point. No information outside the far two cuts
is used. A payment of two is represented by a second Boolean flag.
-/
namespace Strip.CornerCost

set_option maxHeartbeats 0
set_option maxRecDepth 50000

abbrev Bits := Nat → Nat → Bool
abbrev Point := Nat × Nat

def seven (p : Nat → Prop) : Prop :=
  p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7

def eight (p : Nat → Prop) : Prop := seven p ∧ p 8

def site (t a b u v l r : Bool) : Prop :=
  (b = true → a = true) ∧
  (u = true ∨ v = true ∨ l = true ∨ r = true ∨ b = true) ∧
  (t = false → a = true ∨
    ((u = true → v = false ∧ l = false ∧ r = false) ∧
    (v = true → l = false ∧ r = false) ∧ (l = true → r = false))) ∧
  (t = false → b = true ∨
    ((u = true → v = true → l = false ∧ r = false) ∧
    (l = true → r = true → u = false ∧ v = false)))

def rules (x a b : Bits) : Prop :=
  x 1 1 = false ∧
  eight (fun i => x 0 i = false ∧ x i 0 = false ∧
    (x 1 i = true → a 1 i = true) ∧ (x i 1 = true → a i 1 = true)) ∧
  seven (fun i => seven (fun j =>
    (x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false) ∧
    site (x i j) (a i j) (b i j) (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1))))

def axis : List Nat := [1,2,3,4,5,6,7,8]
def cells : List Point := axis.flatMap fun i => axis.map fun j => (i,j)

/-- Recurrence witnessing enough paid units in a suffix. -/
def one (a : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => a i j = true ∨ one a ps

def two (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => b i j = true ∨ (a i j = true ∧ one a ps) ∨ two a b ps

def three (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ one a ps) ∨ (a i j = true ∧ two a b ps) ∨ three a b ps

theorem corner (x a b : Bits) : rules x a b → three a b cells := by
  dsimp only [rules, eight, seven, Nat.reduceAdd, Nat.reduceSub, cells, axis,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  window_proof

end Strip.CornerCost
