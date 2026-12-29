import Strip.PaletteRules
namespace Strip.PaletteWindow
open CornerCost

structure Probes (C : Bits) (P A Q : Paint) : Prop where
  frame : ∀ j, j=1 ∨ j=18 → Q 7 j ≠ 0
  vertical : ∀ j, j=1 ∨ j=18 → C 8 j = true → Q 7 j ≠ A 8 j
  across : ∀ j k, (j=15 ∧ k=16) ∨ (j=4 ∧ k=3) → C 7 k = true → Q 7 j ≠ A 7 k
  retained : ∀ j y i k, ((j=1 ∨ j=18) ∧ y=8 ∧ i=j ∨
      (j=15 ∧ i=16 ∨ j=4 ∧ i=3) ∧ y=7) →
    ∀ r, 1 ≤ k → k ≤ 18 → (r=7 ∧ (k+1=j ∨ j+1=k) ∨ k=j ∧ (r=6 ∨ r=8)) →
      (r≠y ∨ k≠i) → C y i = true → C r k = true → Q 7 j ≠ P r k

end Strip.PaletteWindow
