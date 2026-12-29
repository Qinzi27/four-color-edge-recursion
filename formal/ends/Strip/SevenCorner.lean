import Strip.SixCorner

/-!
# A second end-cap reduction using seams

Columns 9 and 10 are the centre pair, with coordinates exchanged by
reflection. The two eleven-row ends are disjoint at height at least 22.
The end costs at most 13 when the whole board costs at most 25 and the
other end has its guaranteed 12. At least one half costs at most 6.
-/
namespace Strip.SevenCorner
open CornerCost SixCorner CornerGrid CornerSharp FeeWords EndTen

def nine (p : Nat → Prop) := eight p ∧ p 9
def eleven (p : Nat → Prop) := nine p ∧ p 10 ∧ p 11

def row (x : Bits) (i : Nat) : Prop :=
  x i 1 = false ∧ x i 2 = true ∧ x i 3 = false ∧
  x i 4 = false ∧ x i 5 = true ∧ x i 6 = false ∧
  x i 7 = false ∧ x i 8 = true ∧ x i 9 = false

def seam (x : Bits) : Prop :=
  x 1 9 = false ∧ x 1 10 = false ∧
  x 2 9 = false ∧ x 2 10 = false ∧ x 3 9 = false ∧ x 3 10 = false

def rules (rows : (Nat → Prop) → Prop) (x a b : Bits) : Prop :=
  nine (fun j => x 0 j = false ∧ (x 1 j = true → a 1 j = true) ∧
    turn (x 1 j) (b 1 j) (x 0 j) (x 2 j) (x 1 (j-1)) (x 1 (j+1))) ∧
  rows (fun i => x i 0 = false ∧ (x i 1 = true → a i 1 = true) ∧
    turn (x i 1) (b i 1) (x (i-1) 1) (x (i+1) 1) (x i 0) (x i 2)) ∧
  rows (fun i => nine (fun j =>
    SixCorner.site (x i j) (a i j) (b i j) (x (i-1) j) (x (i+1) j)
      (x i (j-1)) (x i (j+1)))) ∧
  forkFree x ∧ forkFree (fun i j => x j i)

def short : List Point := axis.flatMap fun i => [1,2,3,4,5,6,7,8,9].map fun j => (i,j)
def tall : List Point := [1,2,3,4,5,6,7,8,9,10,11].flatMap fun i =>
  [1,2,3,4,5,6,7,8,9].map fun j => (i,j)

def cost7 (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ five a b ps) ∨
    (a i j = true ∧ RimTen.six a b ps) ∨ cost7 a b ps

def cost8 (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ RimTen.six a b ps) ∨
    (a i j = true ∧ cost7 a b ps) ∨ cost8 a b ps

def Low := ∀ x a b : Bits, rules eleven x a b →
    forkFree (fun i j => x i (j+3)) → ¬cost7 a b tall →
    (x 1 9 = false ∧ x 1 10 = true) ∨ (row x 1 ∧ row x 2 ∧ seam x)

def Edge := ∀ x a b : Bits, rules eight x a b → ¬cost8 a b short →
    x 1 9 = true → x 1 10 = true

def Align := ∀ x a b : Bits, rules eight x a b → ¬cost8 a b short →
    seam x → row x 1 ∧ row x 2

end Strip.SevenCorner
