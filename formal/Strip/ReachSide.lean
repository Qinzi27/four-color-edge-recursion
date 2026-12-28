import Strip.Rigidity

/-!
# A vertical continuation at a side tree

Separate the side tree and its immediate vertical neighbours from
another tree cell in the dry row. The crossing edge cannot leave
this set horizontally, since every pin on the dry row has no
vertical contact. Its new endpoint cannot be a corner.
-/

namespace Strip.ReachSide

open Grid Prune Cells Cost Band

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {y : Nat} {i : Fin n}

theorem extend (D : Chart.Data w T) (dry : Dry w T y) (deep : Rigidity.Deep w y)
    (hi : (y,i) ∈ T) (side : ¬ Centre i)
    (other : ∃ j : Fin n, (y,j) ∈ T ∧ j ≠ i)
    (only : ∀ j, Marked w (y,j) → ∀ z : Nat, Next y z → (z,j) ∉ T) :
    ∃ z x : Nat, Next y z ∧ Next z x ∧ x ≠ y ∧ (z,i) ∈ T ∧ (x,i) ∈ T ∧ Mid w x := by
  obtain ⟨j, hj, ji⟩ := other
  let Q : Cell n → Prop := fun p => p.2 = i ∧ (p.1 = y ∨ Next y p.1)
  have start : Q (y,i) := ⟨rfl, Or.inl rfl⟩
  have stop : ¬ Q (y,j) := fun h => ji h.1
  obtain ⟨⟨z,k⟩, p, tz, tp, hz, np, adj⟩ :=
    Connected.crossing D.core Q hi hj start stop
  change k = i ∧ (z = y ∨ Next y z) at hz
  obtain ⟨ki, close⟩ := hz
  subst k
  rcases splitTouch adj with ⟨x, zx, rfl⟩ | ⟨b, ib, rfl⟩
  · have xy : x ≠ y := fun eq => np ⟨rfl, Or.inl eq⟩
    have yz : Next y z := close.resolve_left (by
      intro same
      subst z
      exact np ⟨rfl, Or.inr zx⟩)
    refine ⟨z, x, yz, zx, xy, tz, tp, ?_⟩
    have rim : i.val = 0 ∨ i.val+1 = n := by unfold Centre at side; omega
    have ne : ¬ (x = 0 ∨ x+1 = w.length) :=
      fun h => Tight.noCorner D.core tp ⟨h, rim⟩
    unfold Next at yz zx
    unfold Rigidity.Deep at deep
    unfold Mid
    omega
  · rcases close with same | yz
    · subst z
      exact False.elim (dry.sep i b hi ib tp)
    · exact False.elim (only b (pinNext dry hi ib) z yz tp)

end Strip.ReachSide
