import Strip.Allocation

/-!
# Horizontal covering when just one side is occupied

Every pin in the row must be covered horizontally. If no pin has a
spare contact, two tree cells cannot be two columns apart. A tree
cell then forces another one three columns farther along. Starting
at either end, this forces the distance to the other side to
be one modulo three. All column arithmetic below is zero-based.
-/

namespace Strip.SideCount

open Grid Prune Cells Cost Band Allocation

variable {n : Nat} {w : Board n} {T : List (Point n)} {r : Nat} {i : Fin n}

/-- Without vertical contacts, a pin between two tree cells has no
bend that can consume its second contact. -/
private theorem overlap (K : Strip.Core.Critical w T) (dry : Dry w T r)
    (only : ∀ j, Marked w (r,j) → ∀ z : Nat, Next r z → (z,j) ∉ T)
    (a b c : Fin n) (ha : (r,a) ∈ T) (hc : (r,c) ∈ T)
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
/-- A horizontally covered dry row with width not two modulo three with exactly one
side tree has a spare contact at some actual pin in that row. -/
theorem repeated (hn : 4 ≤ n) (modulus : n%3 ≠ 2) (K : Strip.Core.Critical w T) (dry : Band.Dry w T r)
    (hi : (r,i) ∈ T) (side : ¬ Band.Centre i)
    (uniqueSide : ∀ j, (r,j) ∈ T → ¬ Band.Centre j → j = i)
    (only : ∀ j, Cells.Marked w (r,j) → ∀ z : Nat, Band.Next r z → (z,j) ∉ T) :
    ∃ j, Cells.Marked w (r,j) ∧ 1 ≤ Angles.extra T (r,j) := by
  apply Classical.byContradiction
  intro none
  have cover (c : Fin n) (hc : (r,c) ∉ T) :
      ∃ k : Fin n, Near c k ∧ (r,k) ∈ T := by
    have pin := (dry.fill c).resolve_right hc
    obtain ⟨p, hp, adj⟩ := K.dominates _ pin
    rcases splitTouch adj with ⟨z, step, rfl⟩ | ⟨k, near, rfl⟩
    · exact False.elim (only c pin z step hp)
    · exact ⟨k, near, hp⟩
  have move (a d : Fin n) (ha : (r,a) ∈ T)
      (dist : a.val + 3 = d.val ∨ d.val + 3 = a.val) : (r,d) ∈ T := by
    -- The weighted averages are the two intermediate columns,
    -- in order from a to d for either orientation.
    let b : Fin n := ⟨(2*a.val+d.val)/3, by omega⟩
    let c : Fin n := ⟨(a.val+2*d.val)/3, by omega⟩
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
  -- The opposite endpoint is not a tree cell. The distance from
  -- any tree cell to that endpoint is therefore one modulo three.
  have distance (b : Fin n) (endCol : b.val = 0 ∨ b.val+1 = n)
      (free : (r,b) ∉ T) (d : Nat) :
      ∀ a : Fin n, (a.val + d = b.val ∨ b.val + d = a.val) →
        (r,a) ∈ T → d%3 = 1 := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a sep tree
      by_cases nearEnd : d ≤ 2
      · have ne : a.val ≠ b.val := by
          intro eq
          have same : a = b := Fin.ext eq
          subst a
          exact free tree
        obtain ⟨k, near, hk⟩ := cover b free
        have avoid : ¬ Near a k := fun h => dry.sep a k tree h hk
        unfold Near Next at near avoid
        omega
      · let v := if a.val < b.val then a.val + 3 else a.val - 3
        have bounds : v < n ∧ (a.val+3 = v ∨ v+3 = a.val) ∧
            (v + (d-3) = b.val ∨ b.val + (d-3) = v) := by
          unfold v
          split <;> omega
        let c : Fin n := ⟨v, bounds.1⟩
        have step3 := move a c tree bounds.2.1
        have rem := ih (d-3) (by omega) c bounds.2.2 step3
        omega
  let b : Fin n := ⟨if i.val = 0 then n-1 else 0, by split <;> omega⟩
  have ends : (b.val = 0 ∨ b.val+1 = n) ∧ b.val ≠ i.val ∧
      (i.val + (n-1) = b.val ∨ b.val + (n-1) = i.val) := by
    unfold Centre at side
    dsimp [b]
    split <;> omega
  have free : (r,b) ∉ T := by
    intro hit
    have eq := uniqueSide b hit (by unfold Centre; omega)
    exact ends.2.1 (congrArg Fin.val eq)
  have rem := distance b ends.1 free (n-1) i ends.2.2 hi
  omega

end Strip.SideCount
