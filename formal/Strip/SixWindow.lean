import Strip.ForkWindow

/-!
# Six units at a corner

After restoring all vertical endpoints to the local count, a tree cell
with exactly one neighbour on either axis contributes a unit. One cell
may satisfy both tests, so it is charged once. We apply the same
five-pin obstruction along both incident sides of the rectangle.
-/
namespace Strip.SixWindow
open CornerCost ForkWindow
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def single (x y : Bool) : Prop :=
  x = true ∧ y = false ∨ x = false ∧ y = true

def rule (r t a b u d l e : Bool) : Prop :=
  (t = true → u = true ∨ d = true ∨ l = true ∨ e = true) ∧
  (t = false → u = false → d = false → l = false → e = false → b = true) ∧
  (t = false → u = true → d = true → l = false → e = false → a = true) ∧
  (t = false → u = false → d = false → l = true → e = true → a = true) ∧
  (b = true → a = true) ∧
  (r = true → t = true → a = true) ∧
  (t = true → (single u d ∨ single l e) → a = true ∧ (r = true → b = true))

def side (x : Bits) : Prop :=
  prohibit x 1 ∧ prohibit x 2 ∧ prohibit x 3 ∧ prohibit x 4 ∧ prohibit x 5

def claim (x a b : Bits) : Prop :=
  x 1 1 = false ∧
  eight (fun i => x 0 i = false ∧ x i 0 = false) ∧
  eight (fun i => eight (fun j =>
    (x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false) ∧
    rule (decide (i=1 ∨ j=1)) (x i j) (a i j) (b i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)))) ∧
  side x ∧ side (fun i j => x j i)

def four (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ two a b ps) ∨ (a i j = true ∧ three a b ps) ∨ four a b ps

def five (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ three a b ps) ∨ (a i j = true ∧ four a b ps) ∨ five a b ps

def six (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ four a b ps) ∨ (a i j = true ∧ five a b ps) ∨ six a b ps

theorem result (x a b : Bits) : claim x a b → six a b cells := by
  dsimp only [claim, eight, seven, Nat.reduceAdd, Nat.reduceSub,
    cells, axis,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,side,prohibit]
  window_proof
end Strip.SixWindow
