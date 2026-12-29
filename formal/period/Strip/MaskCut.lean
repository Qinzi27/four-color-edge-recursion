import Strip.MaskWindow
import Strip.PaletteRules

/-!
# Local exclusion target for one pair of end budgets

A contradiction may use any subset of the necessary geometric and
colour constraints. Both choices of the omitted colour are allowed.
-/
namespace Strip.MaskCut
open CornerCost PaletteWindow

def Reject (mode : Bits → Prop) (a b : Nat) :=
  ∀ (X : Bits) (d : Fin 4) (C : Bits) (P L H V : Paint),
    MaskWindow.Valid X a b → mode X → Rules d X C P L H V →
    (d = 0 ∨ d = 3) → False

end Strip.MaskCut
