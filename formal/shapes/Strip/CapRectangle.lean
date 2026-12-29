import Strip.CornerGrid
import Strip.Branches

/-!
# A forbidden 10-by-4 rectangle in an eleven-row end

A perimeter made of tree vertices survives the purely local tests. The
remaining twenty-three vertices would connect two different branches
after removing the corner. Rows here are one-based inward distances,
columns are zero-based physical grid indices.
-/

namespace Strip.CapRectangle

open Grid Prune Cells Strip.Core Connected CornerGrid

variable {m : Nat} {v : Bool} {w : Board} {T : Sites}

/-- Exactly the perimeter tested in the end-mask reduction. -/
def Full (m : Nat) (T : Sites) (v : Bool) : Prop :=
  (∀ j : Fin 18, 4 ≤ j.val → j.val ≤ 13 →
    (yAt m v 2,j) ∈ T ∧ (yAt m v 5,j) ∈ T) ∧
  (∀ r : Nat, 3 ≤ r → r ≤ 4 → (yAt m v r,4) ∈ T ∧ (yAt m v r,13) ∈ T)

private def line (k : Nat) : Nat :=
  if k ≤ 8 then 2 else if k ≤ 11 then k-6 else if k ≤ 20 then 5 else 25-k

private def col (k : Nat) : Fin 18 :=
  ⟨min 17 (if k ≤ 8 then k+5 else if k ≤ 11 then 13 else if k ≤ 20 then 24-k else 4),
    by omega⟩

private def point (m : Nat) (v : Bool) (k : Nat) : Cell 18 := (yAt m v (line k),col k)

/-- The certificate consists of 23 vertices, in order from the first
to the second neighbour of the deleted corner. -/
private theorem perimeter (k : Fin 23) :
    2 ≤ line k.val ∧ line k.val ≤ 5 ∧ 4 ≤ (col k.val).val ∧ (col k.val).val ≤ 13 ∧
    (line k.val = 2 → 5 ≤ (col k.val).val) ∧
    (line k.val = 2 ∨ line k.val = 5 ∨ col k.val = 4 ∨ col k.val = 13) := by
  unfold line col
  simp only [Fin.ext_iff]
  repeat' first | omega | split

private theorem adjacent (k : Fin 22) :
    (line k.val = line (k.val+1) ∧
      ((col k.val).val+1 = (col (k.val+1)).val ∨ (col (k.val+1)).val+1 = (col k.val).val)) ∨
    (col k.val = col (k.val+1) ∧
      (line k.val+1 = line (k.val+1) ∨ line (k.val+1)+1 = line k.val)) := by
  revert k
  decide +kernel

private theorem step (big : 5 ≤ m) (v : Bool) (k : Nat) (small : k < 22) :
    Touch (point m v k) (point m v (k+1)) := by
  have h := adjacent ⟨k,small⟩
  have l := (perimeter ⟨k,by omega⟩).2.1
  have u := (perimeter ⟨k+1,by omega⟩).2.1
  have a := (perimeter ⟨k,by omega⟩).1
  have b := (perimeter ⟨k+1,by omega⟩).1
  dsimp only at h l u a b
  cases v <;> simp only [Touch,Forward,point,yAt,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem kept (big : 5 ≤ m) (hit : Full m T v)
    (k : Nat) (small : k ≤ 22) :
    point m v k ∈ T ∧ point m v k ≠ (yAt m v 2,4) := by
  obtain ⟨a,b,c,d,away,cases⟩ := perimeter ⟨k,by omega⟩
  dsimp only at a b c d away cases
  unfold point
  constructor
  · rcases cases with h|h|h|h
    · rw [h]
      exact (hit.1 _ c d).1
    · rw [h]
      exact (hit.1 _ c d).2
    · by_cases q : line k = 5
      · rw [q]
        exact (hit.1 _ c d).2
      rw [h]
      exact (hit.2 _ (by omega) (by omega)).1
    · by_cases q : line k = 2
      · rw [q]
        exact (hit.1 _ c d).1
      by_cases r : line k = 5
      · rw [r]
        exact (hit.1 _ c d).2
      rw [h]
      exact (hit.2 _ (by omega) (by omega)).2
  · intro eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    cases v <;> simp [yAt] at e <;> omega

theorem exclude (K : Critical w T) (big : 5 ≤ w.length) (v : Bool) :
    ¬ Full w.length T v := by
  intro hit
  let x : Cell 18 := (yAt w.length v 2,4)
  have tree : x ∈ T := (hit.1 4 (by decide) (by decide)).1
  have before (k : Nat) (small : k ≤ 22) :
      point w.length v k ∈ T.erase x :=
    ((erase_info K.nd tree).2.2 _).mpr (kept big hit k small)
  have path (k : Nat) (small : k ≤ 22) :
      Reach (T.erase x) (point w.length v 0) (point w.length v k) := by
    induction k with
    | zero => exact .stay (before _ small)
    | succ k ih => exact .step (ih (by omega)) (before _ small) (step big v _ (by omega))
  apply Branches.separate K tree _ _ _ (path 22 (by decide))
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · change Touch (yAt w.length v 2,(4 : Fin 18)) (yAt w.length v 3,4)
    cases v <;> simp [Touch,Forward,yAt] <;> omega
  · intro eq
    have bad : (5 : Fin 18) = 4 := congrArg Prod.snd eq
    exact absurd bad (by decide)

end Strip.CapRectangle
