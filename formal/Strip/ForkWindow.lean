import Strip.CornerCost

/-!
# Three residual units in an open corner

The charged sites have one-based inward coordinates from 1 to 8.
The ninth row and column are read only for neighbours and squares,
and the bits on the far cuts have no prescribed values. The padding
at zero is outside the board. The condition on five consecutive columns
is proved from single releases in ForkRelease. All other implications
are verified for real boards in ForkCap. The propositional proof uses
the reconstruction procedure in PropTrace.
-/
namespace Strip.ForkWindow
open CornerCost
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- Five consecutive non-tree cells followed by five tree cells one
row inwards prevent a further inward branch at the middle column. -/
def prohibit (x : Bits) (j : Nat) : Prop :=
  x 1 j = false → x 1 (j+1) = false → x 1 (j+2) = false →
  x 1 (j+3) = false → x 1 (j+4) = false →
  x 2 j = true → x 2 (j+1) = true → x 2 (j+2) = true →
  x 2 (j+3) = true → x 2 (j+4) = true → x 3 (j+2) = false

/-- Here r is a rim flag, c denotes a standard column, and t marks
the tree. The two charge flags a and b mean at least one and at least
two units. The final implication detects strictness in the local
degree inequality after reserving the standard vertical endpoints. -/
def localRule (r c t a b u d l e : Bool) : Prop :=
  (t = true → u = true ∨ d = true ∨ l = true ∨ e = true) ∧
  (t = false → u = false → d = false → l = false → e = false → b = true) ∧
  (t = false → u = true → d = true → l = false → e = false → a = true) ∧
  (t = false → u = false → d = false → l = true → e = true → a = true) ∧
  (b = true → a = true) ∧
  (r = true → t = true → a = true) ∧
  (t = true → (l = false ∨ e = false) →
    (u = false ∧ d = false ∨
      c = false ∧ (u = false ∨ d = false) ∨
      u = true ∧ d = true ∧ (l = true ∨ e = true)) →
    a = true ∧ (r = true → b = true))

/-- No extension hypothesis is imposed at either open cut. -/
def claim (x a b : Bits) : Prop :=
  x 1 1 = false ∧
  eight (fun i => x 0 i = false ∧ x i 0 = false) ∧
  eight (fun i => eight (fun j =>
    (x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false) ∧
    localRule (decide (i=1 ∨ j=1)) (decide (j%3=2)) (x i j) (a i j) (b i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)))) ∧
  prohibit x 1 ∧ prohibit x 2 ∧ prohibit x 3 ∧ prohibit x 4 ∧ prohibit x 5

/-- Uniform implication for the abstract Boolean corner. The final
proof term is checked by the Lean kernel. -/
theorem result (x a b : Bits) : claim x a b → three a b cells := by
  dsimp only [claim, eight, seven, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod,
    cells, axis,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,prohibit]
  window_proof
end Strip.ForkWindow
