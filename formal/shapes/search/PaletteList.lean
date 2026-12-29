import PaletteView

/-! # Collecting concrete colour exclusions without trusting a list of answers -/
namespace Strip.PaletteList
open PaletteView

structure Entry where
  width : Nat
  height : Nat
  mask : Nat
  missing : Nat

def Rejects (xs : List Entry) : Prop :=
  ∀ e ∈ xs, (e.width = 10 ∨ e.width = 18) ∧ e.height ≤ 11 ∧
    (View e.width e.height e.mask e.missing → False)

theorem empty : Rejects [] := by
  intro e h
  contradiction

theorem cons {W H A D : Nat} {xs : List Entry}
    (h : View W H A D → False) (w : W = 10 ∨ W = 18) (b : H ≤ 11)
    (t : Rejects xs) : Rejects (⟨W,H,A,D⟩::xs) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | tail
  · exact ⟨w,b,h⟩
  exact t e tail

theorem join {xs ys : List Entry} (a : Rejects xs) (b : Rejects ys) :
    Rejects (xs++ys) := by
  intro e h
  exact (List.mem_append.mp h).elim (a e) (b e)

end Strip.PaletteList
