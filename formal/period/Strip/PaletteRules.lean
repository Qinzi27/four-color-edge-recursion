import Strip.PaletteWindow

/-!
# Local implications for the symbolic colour window

The bits X record tree membership. A second array C marks supported
pins. For each pin we keep its colour P and a possible replacement A.
The replacement need only be compatible with adjacent retained pins.
The arrays H and V are shared labels on horizontal and vertical edges.
Rows in the window range from one to twelve, inclusive. Restricting
the rules to any smaller set of sites and edges remains valid.
-/
namespace Strip.PaletteWindow
open CornerGrid CornerCost

def star (l r t b : Fin 4) : Prop :=
  l ≠ r ∧ l ≠ t ∧ l ≠ b ∧ r ≠ t ∧ r ≠ b ∧ t ≠ b

def site (d : Fin 4) (x c : Bool) (p a l r t b : Fin 4) : Prop :=
  (x = true → c = false ∧ star l r t b) ∧
  (c = true → p ≠ d ∧ a ≠ p)

def adjacent (x y c e : Bool) (p q a b f : Fin 4) : Prop :=
  (x = true → y = false → e = true ∧ f = q) ∧
  (y = true → x = false → c = true ∧ f = p) ∧
  (c = true → e = true → p ≠ q ∧ a ≠ q ∧ b ≠ p)

def frame (c : Bool) (p a f : Fin 4) : Prop :=
  f = 0 ∧ (c = true → p ≠ 0 ∧ a ≠ 0)

structure Rules (d : Fin 4) (X C : Bits) (P A H V : Paint) : Prop where
  cell : ∀ i j, 1 ≤ i → i ≤ 12 → 1 ≤ j → j ≤ 18 →
    site d (X i j) (C i j) (P i j) (A i j)
      (H i (j-1)) (H i j) (V (i-1) j) (V i j)
  horiz : ∀ i j, 1 ≤ i → i ≤ 12 → 1 ≤ j → j ≤ 17 →
    adjacent (X i j) (X i (j+1)) (C i j) (C i (j+1))
      (P i j) (P i (j+1)) (A i j) (A i (j+1)) (H i j)
  vert : ∀ i j, 1 ≤ i → i ≤ 11 → 1 ≤ j → j ≤ 18 →
    adjacent (X i j) (X (i+1) j) (C i j) (C (i+1) j)
      (P i j) (P (i+1) j) (A i j) (A (i+1) j) (V i j)
  top : ∀ j, 1 ≤ j → j ≤ 18 → frame (C 1 j) (P 1 j) (A 1 j) (V 0 j)
  left : ∀ i, 1 ≤ i → i ≤ 12 → frame (C i 1) (P i 1) (A i 1) (H i 0)
  right : ∀ i, 1 ≤ i → i ≤ 12 → frame (C i 18) (P i 18) (A i 18) (H i 18)

end Strip.PaletteWindow
