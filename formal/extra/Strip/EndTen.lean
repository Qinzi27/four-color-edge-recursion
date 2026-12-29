import Strip.FeeWords
import Strip.CornerEnd
import Strip.EndBudget

/-!
# Extending a low end by two rows

At most seven units in the first eight rows, with at most one unit in
the next two, imply six units on the very first row. Count each half
of width nine separately. A right angle in the second row must be
present if that row contains any horizontal tree edge.
-/
namespace Strip.EndTen
open CornerCost CornerGrid CornerSharp FeeWords Grid Prune RowLedger Incidence

set_option maxHeartbeats 0
set_option maxRecDepth 60000

def nine (p : Nat → Prop) := eight p ∧ p 9
def ten (p : Nat → Prop) := nine p ∧ p 10

def west : List Nat := [1,2,3,4,5,6,7,8,9]
def east : List Nat := [10,11,12,13,14,15,16,17,18]
def part (ys xs : List Nat) := ys.flatMap fun i => xs.map fun j => (i,j)

def five (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ three a b ps) ∨
    (a i j = true ∧ CornerSharp.four a b ps) ∨ five a b ps

def noTurn (x : Bits) := columns fun j =>
  x 2 j = true → (x 1 j = true ∨ x 3 j = true) →
  x 2 (j-1) = false ∧ x 2 (j+1) = false

def layout (x a b : Bits) :=
  x 1 1 = false ∧ x 1 18 = false ∧
  columns (fun j => x 0 j = false ∧ (x 1 j = true → a 1 j = true)) ∧
  ten (fun i => x i 0 = false ∧ x i 19 = false ∧
    (x i 1 = true → a i 1 = true) ∧ (x i 18 = true → a i 18 = true) ∧
    pairs (fun j => x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false) ∧
    columns (fun j => CornerCost.site (x i j) (a i j) (b i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)))) ∧
  (noTurn x → flat x 2)

def low (a b : Bits) (s : List Nat) := ¬ CornerSharp.four a b (part axis s)
def moderate (a b : Bits) (s : List Nat) := ¬ five a b (part axis s)

theorem sharp (x a b : Bits) :
    layout x a b → moderate a b west → moderate a b east →
    (low a b west ∨ low a b east) → ¬ two a b (part [9,10] (west++east)) →
    three a b (part [1] west) ∧ three a b (part [1] east) := by
  dsimp only [layout,flat,noTurn,columns,pairs,ten,nine,eight,seven,Nat.reduceAdd,
    Nat.reduceSub,low,moderate,part,axis,west,east,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

end Strip.EndTen
