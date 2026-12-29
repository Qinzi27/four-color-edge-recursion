import Strip.PaletteWindow

/-!
# Necessary local conditions on a reflected full-width end mask

Rows 1 through 11 pay the sharp charge. Row 12 supplies the neighbours
of the last charged row. Columns 0, 19 and row 0 are zero padding.
-/
namespace Strip.MaskWindow
open CornerCost

def view (X : Bits) (h : Bool) : Bits :=
  fun r c => if h then X r (19-c) else X r c

def half (X : Bits) (h : Bool) := LocalNine.half (view X h)

def Full (X : Bits) : Prop :=
  (∀ j, 5 ≤ j → j ≤ 14 → X 2 j = true ∧ X 5 j = true) ∧
  (∀ i, 3 ≤ i → i ≤ 4 → X i 5 = true ∧ X i 14 = true)

structure Valid (X : Bits) (a b : Nat) : Prop where
  top : ∀ j, X 0 j = false
  left : ∀ i, X i 0 = false
  right : ∀ i, X i 19 = false
  corners : X 1 1 = false ∧ X 1 18 = false
  rectangle : ¬ Full X
  first : 6 ≤ half X false ∧ half X false ≤ a
  last : 6 ≤ half X true ∧ half X true ≤ b

def Centre (j : Nat) := 1 ≤ j ∧ j ≤ 18 ∧ j%3 = 2

def Active (X : Bits) (j : Nat) : Prop :=
  Centre j ∧ ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ X i j = true ∧ (X i (j-1) = true ∨ X i (j+1) = true)

def A (X : Bits) : Prop :=
  (∃ j, Centre j ∧ X 6 j = false) ∨
  (∃ j k l, j < k ∧ k < l ∧ Active X j ∧ Active X k ∧ Active X l)

structure B (X : Bits) : Prop where
  entry : ∀ j, Centre j → X 11 j = true
  guardRow : ∀ j, 1 ≤ j → j ≤ 18 → (X 12 j = true ↔ j%3=2)
  cut : ∀ j, 2 ≤ j → j ≤ 16 → ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ X i j = true ∧ X i (j+1) = true

end Strip.MaskWindow
