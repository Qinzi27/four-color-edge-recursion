import Strip.Allocation

/-!
# Horizontal covering when just one side is occupied

Every pin in the row must be covered horizontally. If no pin has a
spare contact, two tree cells cannot be two columns apart. A tree
cell then forces another one three columns farther along. Starting
at either end of eighteen columns, five steps leave an uncovered
pin at the other end. All column arithmetic below is zero-based.
-/

namespace Strip.SideCount

open Grid Prune Cells Cost Band Allocation

variable {w : Board} {T : List Point} {r : Nat} {i : Fin 18}

/-- Without vertical contacts, a pin between two tree cells has no
bend that can consume its second contact. -/
private theorem overlap (K : Strip.Core.Critical w T) (dry : Dry w T r)
    (only : ∀ j, Marked w (r,j) → ∀ z : Nat, Next r z → (z,j) ∉ T)
    (a b c : Fin 18) (ha : (r,a) ∈ T) (hc : (r,c) ∈ T)
    (ab : Near a b) (cb : Near c b) (ne : c ≠ a) :
    ∃ j, Marked w (r,j) ∧ 1 ≤ Angles.extra T (r,j) := by
  have pin := pinNext dry ha ab
  refine ⟨b, pin, Angles.isolated K ha hc (row r (nearFlip ab))
    (row r (nearFlip cb)) (fun eq => ne (congrArg Prod.snd eq)) ?_⟩
  rintro ⟨z,k⟩ bend
  obtain ⟨_, vert, _, _, arm⟩ := Angles.mem_bends.mp bend
  have step : Next z r := vert
  exact False.elim (only b pin z (nextFlip step) arm)

set_option maxHeartbeats 2000000 in
/-- A horizontally covered dry row of width eighteen with exactly one
side tree has a spare contact at some actual pin in that row. -/
theorem repeated (K : Strip.Core.Critical w T) (dry : Band.Dry w T r)
    (hi : (r,i) ∈ T) (side : ¬ Band.Centre i)
    (uniqueSide : ∀ j, (r,j) ∈ T → ¬ Band.Centre j → j = i)
    (only : ∀ j, Cells.Marked w (r,j) → ∀ z : Nat, Band.Next r z → (z,j) ∉ T) :
    ∃ j, Cells.Marked w (r,j) ∧ 1 ≤ Angles.extra T (r,j) := by
  apply Classical.byContradiction
  intro none
  have cover (c : Fin 18) (hc : (r,c) ∉ T) :
      ∃ k : Fin 18, Near c k ∧ (r,k) ∈ T := by
    have pin := (dry.fill c).resolve_right hc
    obtain ⟨p, hp, adj⟩ := K.dominates _ pin
    rcases splitTouch adj with ⟨z, step, rfl⟩ | ⟨k, near, rfl⟩
    · exact False.elim (only c pin z step hp)
    · exact ⟨k, near, hp⟩
  have move (a d : Fin 18) (ha : (r,a) ∈ T)
      (dist : a.val + 3 = d.val ∨ d.val + 3 = a.val) : (r,d) ∈ T := by
    -- The weighted averages are the two intermediate columns,
    -- in order from a to d for either orientation.
    let b : Fin 18 := ⟨(2*a.val+d.val)/3, by omega⟩
    let c : Fin 18 := ⟨(a.val+2*d.val)/3, by omega⟩
    have ab : Near a b := by unfold Near Next; dsimp [b]; omega
    have cb : Near c b := by unfold Near Next; dsimp [c,b]; omega
    have ne : c ≠ a := by
      intro eq
      have same := congrArg Fin.val eq
      dsimp [c] at same
      omega
    have hc : (r,c) ∉ T := fun h => none (overlap K dry only a b c ha h ab cb ne)
    obtain ⟨k, near, hk⟩ := cover c hc
    have sep : ¬ Near a k := fun h => dry.sep a k ha h hk
    have eq : k = d := by
      apply Fin.ext
      unfold Near Next at near sep
      dsimp [c] at near
      omega
    subst k
    exact hk
  have trapped (a c : Fin 18) (ha : (r,a) ∈ T)
      (last : (i.val = 0 ∧ a.val = 15 ∧ c.val = 17) ∨
              (i.val = 17 ∧ a.val = 2 ∧ c.val = 0)) : False := by
    have hc : (r,c) ∉ T := by
      intro h
      have eq := uniqueSide c h (by unfold Centre; omega)
      have same := congrArg Fin.val eq
      omega
    obtain ⟨k, near, hk⟩ := cover c hc
    have ak : Near a k := by unfold Near Next at near ⊢; omega
    exact dry.sep a k ha ak hk
  have ends : i = 0 ∨ i = 17 := by
    unfold Centre at side
    by_cases left : i.val = 0
    · exact Or.inl (Fin.ext left)
    · exact Or.inr (Fin.ext (show i.val = 17 by omega))
  rcases ends with e | e
  · subst i
    have h3 := move 0 3 hi (by decide)
    have h6 := move 3 6 h3 (by decide)
    have h9 := move 6 9 h6 (by decide)
    have h12 := move 9 12 h9 (by decide)
    have h15 := move 12 15 h12 (by decide)
    exact trapped 15 17 h15 (by decide)
  · subst i
    have h14 := move 17 14 hi (by decide)
    have h11 := move 14 11 h14 (by decide)
    have h8 := move 11 8 h11 (by decide)
    have h5 := move 8 5 h8 (by decide)
    have h2 := move 5 2 h5 (by decide)
    exact trapped 2 0 h2 (by decide)

end Strip.SideCount
