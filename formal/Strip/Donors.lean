import Strip.Transfers

/-!
# Local witnesses for the two ways to supply a missing unit

Three consecutive interior cells with vertical tree neighbours, extended
by a horizontal tree cell at either end, supply five different turns.
Alternatively a loose cell and a side turn give a flagged offer. The
vertex of that turn records which row is requesting the unit.
-/

namespace Strip.Donors

open Grid Prune Cells Band Allocation

variable {n : Nat} {w : Board n} {T P F : List (Point n)} {y r : Nat}
    {i j : Fin n}

def Upright (T : List (Point n)) (r : Nat) (i : Fin n) : Prop :=
  (r,i) ∈ T ∧ ∃ v, Next r v ∧ (v,i) ∈ T

def Run (T : List (Point n)) (r : Nat) : Prop :=
  ∃ l i j : Fin n, l.val+1 = i.val ∧ i.val+1 = j.val ∧ Centre l ∧ Centre j ∧
    Upright T r l ∧ Upright T r i ∧ Upright T r j ∧
    ∃ k : Fin n, (r,k) ∈ T ∧ (k.val+1 = l.val ∨ j.val+1 = k.val)

def Side (w : Board n) (T : List (Point n)) (y r : Nat) : Prop :=
  ∃ u i j : Fin n, Loose w T (r,u) ∧ ¬ Centre i ∧
    (r,i) ∈ T ∧ (y,i) ∈ T ∧ (y,j) ∈ T ∧ Near i j

private theorem turn (L : Incidence.Layout w T P F) {v : Nat}
    (ci : Centre i) (ti : (r,i) ∈ T) (tj : (r,j) ∈ T) (tv : (v,i) ∈ T)
    (ij : Near i j) (rv : Next r v) :
    Valid w T (.bend (v,j) (r,i)) ∧ Transfers.row (.bend (v,j) (r,i)) = r := by
  have bend : (r,i) ∈ Angles.bends T (v,j) :=
    Angles.fromArms ti tj tv rfl rfl ij rv
  exact ⟨⟨Angles.opposite L.core bend,bend⟩, by simp [Transfers.row, ci]⟩

/-- Both horizontal neighbours at the middle vertex give two distinct
tokens, because their opposite corners have different columns. The end
receiving the extension likewise gives two, and the other end gives one. -/
theorem five (L : Incidence.Layout w T P F) (run : Run T r) :
    5 ≤ Transfers.rows w T P F r := by
  obtain ⟨l,i,j,li,ij,cl,cj,⟨tl,a,ra,ta⟩,⟨ti,b,rb,tb⟩,⟨tj,c,rc,tc⟩,k,tk,ext⟩ := run
  have ci : Centre i := by unfold Centre; omega
  have left := turn L cl tl ti ta (Or.inl li) ra
  have midL := turn L ci ti tl tb (Or.inr li) rb
  have midR := turn L ci ti tj tb (Or.inl ij) rb
  have right := turn L cj tj ti tc (Or.inr ij) rc
  rcases ext with kl | jk
  · have extra := turn L cl tl tk ta (Or.inr kl) ra
    apply Transfers.atLeast L [.bend (a,i) (r,l), .bend (b,l) (r,i),
      .bend (b,j) (r,i), .bend (c,i) (r,j), .bend (a,k) (r,l)]
    · simp <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact left
      · exact midL
      · exact midR
      · exact right
      · exact extra
  · have extra := turn L cj tj tk tc (Or.inl jk) rc
    apply Transfers.atLeast L [.bend (a,i) (r,l), .bend (b,l) (r,i),
      .bend (b,j) (r,i), .bend (c,i) (r,j), .bend (c,k) (r,j)]
    · simp <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact left
      · exact midL
      · exact midR
      · exact right
      · exact extra

/-- The loose cell belongs to the donor. The horizontal edge lies on
the requesting row, so its side turn is assigned to the opposite pin
on the donor row. -/
theorem flag (L : Incidence.Layout w T P F) (yr : Next y r) (side : Side w T y r) :
    Transfers.Flag w T y r := by
  obtain ⟨u,i,j,loose,ci,ri,yi,yj,ij⟩ := side
  have rim : Border w (r,i) := by
    unfold Centre at ci
    simp only [Border]
    omega
  have bend : (y,i) ∈ Angles.bends T (r,j) :=
    Angles.fromArms yi yj ri rfl rfl ij yr
  exact ⟨(r,u),(r,i),(r,j),(y,i),loose,rfl,⟨ri,rim⟩,rfl,
    ⟨Angles.opposite L.core bend,bend⟩,by simp [Transfers.row, ci],rfl⟩

end Strip.Donors
