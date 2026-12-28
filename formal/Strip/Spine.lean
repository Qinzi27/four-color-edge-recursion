import Strip.Chart

/-!
# A straight column of the critical tree forces even height

We only track the frame colour (1 in Fin 4). Every strictly interior
tree vertex has exactly one edge with this label because the pins
never use it. When all its tree neighbours lie in the column, the
frame label must therefore alternate on consecutive vertical edges.
The extreme rows meet the actual frame, so neither extreme edge
can have that label. Horizontal branches at the endpoints are allowed.
-/

namespace Strip.Spine

open Grid Prune Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}

private theorem down (r : Nat) (i : Fin n) : Touch (r,i) (r+1,i) :=
  Or.inl (Or.inl ⟨rfl, rfl⟩)

private theorem vertical {i : Fin n} {r : Nat} {p : Cell n}
    (adj : Touch (r+1,i) p) (col : p.2 = i) :
    p = (r,i) ∨ p = (r+2,i) := by
  have row : p.1 = r ∨ p.1 = r+2 := by
    have val : p.2.val = i.val := congrArg Fin.val col
    rcases adj with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩)
    · exact Or.inr h.symm
    · change i.val + 1 = p.2.val at h
      omega
    · change p.1 + 1 = r + 1 at h
      omega
    · change p.2.val + 1 = i.val at h
      omega
  exact row.elim (fun h => Or.inl (Prod.ext h col)) (fun h => Or.inr (Prod.ext h col))

/-- At the point in row r+1, exactly one of its vertical edges
has label 1. Both edge labels here are read facing down. -/
private theorem turn (D : Chart.Data w T) (r : Nat) (i : Fin n)
    (up : (r,i) ∈ T) (mid : (r+1,i) ∈ T) (bot : (r+2,i) ∈ T)
    (off : ¬ Border w (r+1,i))
    (straight : ∀ p, p ∈ T → Touch (r+1,i) p → p.2 = i) :
    D.L (r+1,i) (r+2,i) = 1 ↔ D.L (r,i) (r+1,i) ≠ 1 := by
  have rev := D.rev _ _ up mid (down r i)
  rw [rev]
  constructor
  · intro below above
    have same := Chart.unique D mid (Core.flip (down r i)) (down (r+1) i)
      (D.core.sub _ up).1 (D.core.sub _ bot).1 (above.trans below.symm)
    have clash : r = r+2 := congrArg Prod.fst same
    omega
  · intro above
    have unused (q : Cell n) : ¬ Placed w q 1 := by
      intro pin
      exact (D.pins _ _ pin).elim (Ne.symm D.af) (Ne.symm D.bf)
    obtain ⟨q, hq, adj, colour⟩ := Tight.missing D.core mid (D.paint _ mid) 1
      unused (fun h => False.elim (off h))
    rcases vertical adj (straight q hq adj) with e | e
    · rw [e] at colour
      exact False.elim (above colour)
    · rw [e] at colour
      exact colour

/-- Top row index zero gives a non-frame first edge. The alternation
then determines all frame-labelled edges, including the final one. -/
theorem alternating (D : Chart.Data w T) (i : Fin n)
    (full : ∀ r : Nat, r < w.length → (r,i) ∈ T)
    (inside : ∀ r : Nat, 0 < r → r+1 < w.length →
      ∀ p, p ∈ T → Touch (r,i) p → p.2 = i)
    (r : Nat) (hr : r+1 < w.length) :
    D.L (r,i) (r+1,i) = 1 ↔ r % 2 = 1 := by
  induction r with
  | zero =>
    have top := full 0 (by omega)
    have second := full 1 (by omega)
    have ne := Tight.avoidsFrame D.core top (D.paint _ top) (Or.inl rfl)
      (down 0 i) (Chart.inner D top (down 0 i) (D.core.sub _ second).1)
    exact ⟨fun h => False.elim (ne h), fun h => by omega⟩
  | succ r ih =>
    have off : ¬ Border w (r+1,i) := by
      rintro (first | last | side)
      · change r+1 = 0 at first
        omega
      · change r+2 = w.length at last
        omega
      · exact Tight.noCorner D.core (full 0 (by omega)) ⟨Or.inl rfl, side⟩
    have step := turn D r i (full r (by omega)) (full (r+1) (by omega))
      (full (r+2) hr) off (inside (r+1) (by omega) hr)
    change D.L (r+1,i) (r+2,i) = 1 ↔ (r+1) % 2 = 1
    rw [step]
    have prev := ih (by omega)
    constructor
    · intro absent
      have no : r % 2 ≠ 1 := fun e => absent (prev.mpr e)
      omega
    · intro parity equal
      have yes := prev.mp equal
      omega

/-- A full tree column with no horizontal branch on any strictly
interior row is impossible on a rectangle of odd height. -/
theorem even (D : Chart.Data w T) (hm : 3 ≤ w.length) (i : Fin n)
    (full : ∀ r : Nat, r < w.length → (r,i) ∈ T)
    (inside : ∀ r : Nat, 0 < r → r+1 < w.length →
      ∀ p, p ∈ T → Touch (r,i) p → p.2 = i) : w.length % 2 = 0 := by
  let r := w.length - 2
  have last : r+2 = w.length := by dsimp [r]; omega
  have up := full r (by omega)
  have bot := full (r+1) (by omega)
  have border : Border w (r+1,i) := Or.inr (Or.inl last)
  have ne := Tight.avoidsFrame D.core bot (D.paint _ bot) border
    (Core.flip (down r i))
    (Chart.inner D bot (Core.flip (down r i)) (D.core.sub _ up).1)
  have odd : r % 2 ≠ 1 := by
    intro h
    apply ne
    rw [← D.rev _ _ up bot (down r i)]
    exact (alternating D i full inside r (by omega)).mpr h
  omega

end Strip.Spine
