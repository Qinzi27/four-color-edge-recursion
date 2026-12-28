import Strip.Degree

/-!
# A linear cover for the boundary of a grid component

The list B covers all outside neighbours and may contain duplicates or
extra entries. Adding one adjacent cell consumes one entry of B. Among
the at most four neighbours of the new cell we omit its predecessor.
The resulting cover therefore grows by at most two.
-/

namespace Strip.Grow

open Grid Prune

def Boundary {n : Nat} (S B : List (Cell n)) : Prop :=
  ∀ p, p ∈ S → ∀ q, Touch p q → q ∉ S → q ∈ B

/-- Extend the boundary cover along one edge. The two omitted cells
are inside the enlarged list, so deleting them loses no outside neighbour. -/
private theorem extend {n : Nat} {S B : List (Cell n)} {u v : Cell n}
    (cover : Boundary S B) (hu : u ∈ S) (uv : Touch u v) (fresh : v ∉ S) :
    ∃ C : List (Cell n), C.length ≤ B.length + 2 ∧ Boundary (v :: S) C := by
  obtain ⟨nearby, degree, neighbors⟩ := Degree.neighbors v
  have vu : Touch v u := Or.elim uv Or.inr Or.inl
  obtain ⟨old, lenOld, keepOld⟩ := Degree.omit_one (cover u hu v uv fresh)
  obtain ⟨extra, lenExtra, keepExtra⟩ := Degree.omit_one (neighbors u vu)
  refine ⟨old ++ extra, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro p hp q pq out
    have notV : q ≠ v := fun eq => out (List.mem_cons.mpr (.inl eq))
    have notS : q ∉ S := fun mem => out (List.mem_cons.mpr (.inr mem))
    rcases List.mem_cons.mp hp with eq | mem
    · subst p
      have notU : q ≠ u := fun eq => notS (eq.symm ▸ hu)
      exact List.mem_append.mpr (.inr (keepExtra q notU (neighbors q pq)))
    · exact List.mem_append.mpr (.inl (keepOld q notV (cover p mem q pq notS)))

/-- Starting at x, grow a subset of F until it is closed under every
adjacency to another cell of F. F itself need not be duplicate-free. -/
theorem component {n : Nat} {F : List (Cell n)} {x : Cell n} (hx : x ∈ F) :
    ∃ T B : List (Cell n), x ∈ T ∧ (∀ q, q ∈ T → q ∈ F) ∧
      B.length ≤ 2 * F.length + 2 ∧ Boundary T B ∧
      (∀ p, p ∈ T → ∀ q, Touch p q → q ∈ F → q ∈ T) := by
  have grow (k : Nat) : ∀ S B : List (Cell n),
      S.Nodup → x ∈ S → (∀ q, q ∈ S → q ∈ F) →
      S.length + k = F.length → B.length ≤ 2 * S.length + 2 → Boundary S B →
      ∃ T C : List (Cell n), x ∈ T ∧ (∀ q, q ∈ T → q ∈ F) ∧
        C.length ≤ 2 * F.length + 2 ∧ Boundary T C ∧
        (∀ p, p ∈ T → ∀ q, Touch p q → q ∈ F → q ∈ T) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro S B nd start sub slots size cover
      by_cases more : ∃ u ∈ S, ∃ v ∈ F, Touch u v ∧ v ∉ S
      · obtain ⟨u, hu, v, hv, uv, fresh⟩ := more
        have nd' : (v :: S).Nodup := List.nodup_cons.mpr ⟨fresh, nd⟩
        have sub' (q : Cell n) (mem : q ∈ v :: S) : q ∈ F := by
          rcases List.mem_cons.mp mem with eq | h
          · exact eq.symm ▸ hv
          · exact sub q h
        have bound := Degree.card_le nd' sub'
        rw [List.length_cons] at bound
        obtain ⟨C, cost, nextCover⟩ := extend cover hu uv fresh
        exact ih (k-1) (by omega) (v :: S) C nd' (List.mem_cons.mpr (.inr start))
          sub' (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega) nextCover
      · refine ⟨S, B, start, sub, by omega, cover, ?_⟩
        intro p hp q pq hq
        by_cases mem : q ∈ S
        · exact mem
        · exact False.elim (more ⟨p, hp, q, hq, pq, mem⟩)
  obtain ⟨B, degree, neighbors⟩ := Degree.neighbors x
  have sub (q : Cell n) (mem : q ∈ [x]) : q ∈ F := by
    have eq : q = x := by simpa using mem
    exact eq.symm ▸ hx
  have nd : [x].Nodup := by simp
  have positive := Degree.card_le nd sub
  refine grow (F.length - 1) [x] B nd (by simp) sub ?_ ?_ ?_
  · change 1 ≤ F.length at positive
    change 1 + (F.length - 1) = F.length
    omega
  · exact degree
  · intro p hp q pq _
    have eq : p = x := by simpa using hp
    subst p
    exact neighbors q pq

end Strip.Grow
