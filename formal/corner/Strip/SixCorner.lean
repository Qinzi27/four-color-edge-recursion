import Strip.RimTen

namespace Strip.SixCorner
open CornerCost

def forkFree (x : Bits) : Prop :=
  x 1 3 = false → x 1 4 = false → x 1 5 = false → x 1 6 = false → x 1 7 = false →
  x 2 3 = true → x 2 4 = true → x 2 5 = true → x 2 6 = true → x 2 7 = true →
  x 3 5 = false

def turn (t a u v l r : Bool) : Prop :=
  t = true → a = true ∨ ((u = true → v = true) ∧ (v = true → u = true) ∧
    (l = true → r = true) ∧ (r = true → l = true))

def site (t a b u v l r : Bool) : Prop :=
  (b = true → a = true) ∧
  (u = true ∨ v = true ∨ l = true ∨ r = true ∨ b = true) ∧
  turn t a u v l r ∧
  (t = false → u = true → v = true → l = false → r = false → a = true) ∧
  (t = false → l = true → r = true → u = false → v = false → a = true)

def layout (x a b : Bits) : Prop :=
  eight (fun i => x 0 i = false ∧ x i 0 = false ∧
    (x 1 i = true → a 1 i = true) ∧ (x i 1 = true → a i 1 = true) ∧
    turn (x 1 i) (b 1 i) (x 0 i) (x 2 i) (x 1 (i-1)) (x 1 (i+1)) ∧
    turn (x i 1) (b i 1) (x (i-1) 1) (x (i+1) 1) (x i 0) (x i 2)) ∧
  eight (fun i => eight (fun j =>
    site (x i j) (a i j) (b i j) (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1))))

def Sharp := ∀ x a b : Bits, layout x a b → forkFree x → forkFree (fun i j => x j i) →
  RimTen.six a b cells

end Strip.SixCorner
