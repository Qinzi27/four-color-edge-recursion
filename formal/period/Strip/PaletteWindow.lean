import Strip.LocalNine

/-!
# The colour window

Use one-based coordinates from either end and either side. Rows and
columns numbered zero, and column nineteen, belong to the frame.
Horizontal and vertical labels have the coordinates of the endpoint
with smaller column or smaller row, respectively.
-/
namespace Strip.PaletteWindow
open CornerGrid CornerCost

def bits (m : Nat) (T : Sites) (v u : Bool) (i j : Nat) :=
  if j ≤ 18 then mark m T v u i j else false

abbrev Paint := Nat → Nat → Fin 4

end Strip.PaletteWindow
