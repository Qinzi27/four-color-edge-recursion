import Strip.RimFork

/-!
# The same boundary fork, three columns further from the corner
-/
namespace Strip.RimFork
open Grid Prune CornerGrid

set_option maxHeartbeats 1600000
variable {w : Board} {T P F : Sites} {j : Nat}

private def shifted (n : Nat) (v u : Bool) : Box :=
  fun i k => cell n v u i (k+3)

private theorem box (big : 23 ≤ w.length) (v u : Bool) :
    Rect w (shifted w.length v u) := by
  constructor
  · intro i k _ _ _ _
    have within : (shifted w.length v u i k).1 < w.length := by
      cases v <;> simp [shifted,cell,yAt] <;> omega
    exact ⟨_,List.getElem?_eq_getElem within⟩
  · intro k _ _
    cases v <;> simp [Border,shifted,cell,yAt] <;> omega
  · intro i k l _ _ _ _ _ _ _
    cases u <;> simp [Touch,Forward,shifted,cell,xAt,Fin.ext_iff] <;> omega
  · intro i k _ _ _ _
    cases v <;> simp [Touch,Forward,shifted,cell,yAt] <;> omega
  · intro i k r l _ _ _ _ _ _ _ _ _ eq
    cases v <;> cases u <;> simp [shifted,cell,yAt,xAt,Fin.ext_iff] at eq <;> omega

theorem more (L : Incidence.Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (v u : Bool) :
    (∀ i, 6 ≤ i → i ≤ 10 →
      mark w.length T v u 1 i = false ∧ mark w.length T v u 2 i = true) →
      mark w.length T v u 3 8 = false := by
  simp only [mark,decide_eq_true_eq,decide_eq_false_iff_not]
  intro hyp o
  apply branch L.core h (box big v u) _ o.2.2
  intro i lo hi
  have d := hyp (i+3) (by omega) (by omega)
  exact ⟨fun t => d.1 ⟨by decide,by omega,t⟩,d.2.2.2⟩

end Strip.RimFork
