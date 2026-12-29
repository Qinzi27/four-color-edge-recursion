import Std

/-!
# Local colour requirements read from a padded tree mask

A cell in row r and column c (both one-based) has address 20*r+c.
The top and side frame have spare addresses. A width-ten view ends
at an artificial cut. Its exterior neighbour receives the actual edge
label without constraints from another visible site.
-/
namespace Strip.PaletteView

def inside (W H x : Nat) : Bool :=
  decide (1 ≤ x/20 ∧ x/20 ≤ H ∧ 1 ≤ x%20 ∧ x%20 ≤ W)

def rim (x : Nat) : Bool := x/20 == 1 || x%20 == 1 || x%20 == 18

def frame (x : Nat) : Bool := x/20 == 0 || x%20 == 0 || x%20 == 19

def adjacent (x y : Nat) : Bool :=
  x+1 == y || y+1 == x || x+20 == y || y+20 == x

def active (A x : Nat) : Bool := (A / 2^x) % 2 == 1

def pin (W H A x u : Nat) : Bool :=
  inside W H x && !(active A x) && inside W H u && active A u && adjacent x u

def edge (x y : Nat) : Nat := 1000 + 300 * min x y + max x y

def slot (W A x y : Nat) : Nat :=
  if frame y then 0 else if W < y%20 || active A y then edge x y else y

def star (W H A x y z : Nat) : Bool :=
  inside W H x && decide (x/20 < H) && active A x && adjacent x y &&
    adjacent x z && !(y == z)

/-- A single colour per pin and per undirected tree edge. Slot 0 is the
    frame. Slot 300+x is the possible new colour on releasing pin x. -/
structure View (W H A D : Nat) where
  s : Nat → Fin 4
  fixed : s 0 = 0
  banned : ∀ x u, pin W H A x u = true → (s x).val ≠ D
  border : ∀ x u, (pin W H A x u && rim x) = true → s x ≠ 0
  borderAlt : ∀ x u, (pin W H A x u && rim x) = true → s (300+x) ≠ 0
  changed : ∀ x u, pin W H A x u = true → s (300+x) ≠ s x
  proper : ∀ x u y v, (pin W H A x u && pin W H A y v && adjacent x y) = true → s x ≠ s y
  release : ∀ x u y v, (pin W H A x u && pin W H A y v && adjacent x y) = true →
    s (300+x) ≠ s y
  different : ∀ x y z, star W H A x y z = true → s (slot W A x y) ≠ s (slot W A x z)

end Strip.PaletteView
