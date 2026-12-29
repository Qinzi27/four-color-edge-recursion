import PaletteView
import Strip.LocalNine

/-!
# Reading padded addresses on the actual width-eighteen board

Rows increase inwards from either end. The second reflection reads
columns from either side. Padding leaves addresses with remainders 0
and 19 outside the physical rectangle, preventing a horizontal address
step between different rows.
-/

namespace Strip.PaletteCoordinates

open Grid Prune Cells CornerGrid PaletteView

def pt (m : Nat) (v u : Bool) (x : Nat) := cell m v u (x/20) (x%20)

def Good (x : Nat) : Prop := 1 ≤ x/20 ∧ x/20 ≤ 11 ∧ 1 ≤ x%20 ∧ x%20 ≤ 18

variable {w : Board} {v u : Bool} {x y : Nat}

theorem here (big : 23 ≤ w.length) (hx : Good x) : Here w (pt w.length v u x) := by
  unfold Good at hx
  have ok : (pt w.length v u x).1 < w.length := by
    cases v <;> simp [pt,cell,yAt] <;> omega
  exact ⟨_,List.getElem?_eq_getElem ok⟩

theorem border (big : 23 ≤ w.length) (hx : Good x) (r : PaletteView.rim x = true) :
    Border w (pt w.length v u x) := by
  unfold Good at hx
  simp only [PaletteView.rim,Bool.or_eq_true,beq_iff_eq] at r
  cases v <;> cases u <;> simp [Border,pt,cell,yAt,xAt] <;> omega

private theorem consecutive (hx : Good x) (hy : Good y)
    (adj : PaletteView.adjacent x y = true) :
    (x/20 = y/20 ∧ (x%20+1 = y%20 ∨ y%20+1 = x%20)) ∨
      (x%20 = y%20 ∧ (x/20+1 = y/20 ∨ y/20+1 = x/20)) := by
  unfold Good at hx hy
  simp only [PaletteView.adjacent,Bool.or_eq_true,beq_iff_eq] at adj
  rcases adj with ((a|a)|a)|a
  · exact .inl ⟨by omega,.inl (by omega)⟩
  · exact .inl ⟨by omega,.inr (by omega)⟩
  · exact .inr ⟨by omega,.inl (by omega)⟩
  · exact .inr ⟨by omega,.inr (by omega)⟩

private theorem reflected (big : 23 ≤ w.length) (v u : Bool) (a b c d : Nat)
    (la : 1 ≤ a) (ha : a ≤ 11) (lb : 1 ≤ b) (hb : b ≤ 11)
    (lc : 1 ≤ c) (hc : c ≤ 18) (ld : 1 ≤ d) (hd : d ≤ 18)
    (step : (a = b ∧ (c+1 = d ∨ d+1 = c)) ∨ (c = d ∧ (a+1 = b ∨ b+1 = a))) :
    Touch (cell w.length v u a c) (cell w.length v u b d) := by
  cases v <;> cases u <;> simp [Touch,Forward,cell,yAt,xAt,Fin.ext_iff] <;> omega

theorem touch (big : 23 ≤ w.length) (hx : Good x) (hy : Good y)
    (adj : PaletteView.adjacent x y = true) :
    Touch (pt w.length v u x) (pt w.length v u y) := by
  exact reflected big v u _ _ _ _ hx.1 hx.2.1 hy.1 hy.2.1 hx.2.2.1 hx.2.2.2
    hy.2.2.1 hy.2.2.2 (consecutive hx hy adj)

theorem injective (big : 23 ≤ w.length) (hx : Good x) (hy : Good y)
    (e : pt w.length v u x = pt w.length v u y) : x = y := by
  unfold Good at hx hy
  cases v <;> cases u <;> simp [pt,cell,yAt,xAt,Fin.ext_iff] at e <;> omega

end Strip.PaletteCoordinates
