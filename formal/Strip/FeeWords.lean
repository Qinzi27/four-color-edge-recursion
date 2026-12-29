import Strip.CornerCost

/-!
# Forbidden strings of row costs in an eighteen-column interior window

The two flags distinguish positive and double payments. In rows of cost
at most two, their sum is the exact payment. All horizontal guards are
outside the board. A flat row is horizontal-edge free by its two clean
neighbours. The checker reconstructs propositional proofs in the kernel.
-/
namespace Strip.FeeWords

open CornerCost

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def columns (p : Nat → Prop) : Prop :=
  p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧
  p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15 ∧ p 16 ∧ p 17 ∧ p 18

def pairs (p : Nat → Prop) : Prop :=
  p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧
  p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15 ∧ p 16 ∧ p 17

def costSites (i : Nat) : List Point :=
  [(i,1),(i,2),(i,3),(i,4),(i,5),(i,6),(i,7),(i,8),(i,9),(i,10),(i,11),(i,12),(i,13),(i,14),(i,15),(i,16),(i,17),(i,18)]

def exactSite (t a b u v l r wall : Bool) : Prop :=
  site t a b u v l r ∧
  (t = true → b = false ∧ (a = true → wall = true) ∧ (wall = true → a = true)) ∧
  (t = false → a = true →
    (u = false ∧ v = false ∧ l = false ∧ r = false) ∨
      (u = true ∧ v = true) ∨ (l = true ∧ r = true) ∨
      ((u = true ∨ v = true) ∧ (l = true ∨ r = true))) ∧
  (t = false → b = true →
    (u = false ∧ v = false ∧ l = false ∧ r = false) ∨
      (u = true ∧ v = true ∧ (l = true ∨ r = true)) ∨
      (l = true ∧ r = true ∧ (u = true ∨ v = true)))

def units (a b : Bits) (i : Nat) : Nat → Prop
  | 0 => ¬one a (costSites i)
  | 1 => one a (costSites i) ∧ ¬two a b (costSites i)
  | _+2 => two a b (costSites i) ∧ ¬three a b (costSites i)

def border : Nat → Bool
  | 1 | 18 => true
  | _ => false

def layer (x a b : Bits) (i p : Nat) : Prop :=
  x i 0 = false ∧ x i 19 = false ∧
  pairs (fun j => x i j = true → x (i+1) j = true → x i (j+1) = true → x (i+1) (j+1) = false) ∧
  columns (fun j => exactSite (x i j) (a i j) (b i j) (x (i-1) j) (x (i+1) j)
    (x i (j-1)) (x i (j+1)) (border j)) ∧ units a b i p

def flat (x : Bits) (i : Nat) : Prop :=
  pairs (fun j => x i j = true → x i (j+1) = false)

theorem reject000020000 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 0 → layer x a b 5 2 → layer x a b 6 0 → layer x a b 7 0 → layer x a b 8 0 → layer x a b 9 0 →
    flat x 2 → flat x 3 → flat x 5 → flat x 7 → flat x 8 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject0000110000 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 0 → layer x a b 5 1 → layer x a b 6 1 → layer x a b 7 0 → layer x a b 8 0 → layer x a b 9 0 → layer x a b 10 0 →
    flat x 2 → flat x 3 → flat x 8 → flat x 9 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject000010100 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 0 → layer x a b 5 1 → layer x a b 6 0 → layer x a b 7 1 → layer x a b 8 0 → layer x a b 9 0 →
    flat x 2 → flat x 3 → flat x 5 → flat x 7 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject00010010 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 1 → layer x a b 5 0 → layer x a b 6 0 → layer x a b 7 1 → layer x a b 8 0 →
    flat x 2 → flat x 4 → flat x 7 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject0001011000 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 1 → layer x a b 5 0 → layer x a b 6 1 → layer x a b 7 1 → layer x a b 8 0 → layer x a b 9 0 → layer x a b 10 0 →
    flat x 2 → flat x 4 → flat x 9 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject0001001100 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 1 → layer x a b 5 0 → layer x a b 6 0 → layer x a b 7 1 → layer x a b 8 1 → layer x a b 9 0 → layer x a b 10 0 →
    flat x 2 → flat x 4 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject0010101000 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 1 → layer x a b 4 0 → layer x a b 5 1 → layer x a b 6 0 → layer x a b 7 1 → layer x a b 8 0 → layer x a b 9 0 → layer x a b 10 0 →
    flat x 3 → flat x 5 → flat x 7 → flat x 9 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

theorem reject000100200 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 1 → layer x a b 5 0 → layer x a b 6 0 → layer x a b 7 2 → layer x a b 8 0 → layer x a b 9 0 →
    flat x 2 → flat x 4 → flat x 7 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

end Strip.FeeWords
