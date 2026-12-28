import Strip.Prune

/-! A four-element cover of grid neighbors and its cardinality consequence. -/

namespace Strip.Degree

open Grid Prune

/-- On a missing side of the grid we can use the central cell as padding. -/
theorem neighbors {n : Nat} (p : Cell n) :
    ∃ l : List (Cell n), l.length ≤ 4 ∧ ∀ q, Touch p q → q ∈ l := by
  let left : Fin n := ⟨p.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩
  let right : Fin n := if h : p.2.val + 1 < n then ⟨p.2.val + 1, h⟩ else p.2
  refine ⟨[(p.1 + 1, p.2), (p.1, right), (p.1 - 1, p.2), (p.1, left)],
    Nat.le_refl 4, ?_⟩
  intro q adj
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases adj with fwd | rev
  · rcases fwd with ⟨r, c⟩ | ⟨r, c⟩
    · exact Or.inl (Prod.ext r.symm c.symm)
    · have bound : p.2.val + 1 < n := by rw [c]; exact q.2.isLt
      have eq : q.2 = right := by
        unfold right
        rw [dif_pos bound]
        exact Fin.ext c.symm
      exact Or.inr (Or.inl (Prod.ext r.symm eq))
  · rcases rev with ⟨r, c⟩ | ⟨r, c⟩
    · have eq : q.1 = p.1 - 1 := by omega
      exact Or.inr (Or.inr (Or.inl (Prod.ext eq c)))
    · have eq : q.2 = left := by
        apply Fin.ext
        change q.2.val = p.2.val - 1
        omega
      exact Or.inr (Or.inr (Or.inr (Prod.ext r eq)))

theorem omit_one {α : Type} [DecidableEq α] {a : α} {t : List α}
    (h : a ∈ t) :
    ∃ r : List α, t.length = r.length + 1 ∧ ∀ x, x ≠ a → x ∈ t → x ∈ r := by
  induction t with
  | nil => simp at h
  | cons b t ih =>
    by_cases same : a = b
    · subst b
      refine ⟨t, rfl, ?_⟩
      intro x ne mem
      exact (List.mem_cons.mp mem).resolve_left ne
    · obtain ⟨r, len, rest⟩ := ih ((List.mem_cons.mp h).resolve_left same)
      refine ⟨b :: r, ?_, ?_⟩
      · simp only [List.length_cons, len]
      · intro x ne mem
        rcases List.mem_cons.mp mem with eq | hx
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons.mpr (.inr (rest x ne hx))

/-- A list of distinct elements cannot exceed the length of any cover. -/
theorem card_le {α : Type} [DecidableEq α] {s t : List α} (nodup : s.Nodup)
    (sub : ∀ x, x ∈ s → x ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    obtain ⟨r, len, rest⟩ := omit_one (sub a (List.mem_cons.mpr (.inl rfl)))
    have cover (x : α) (hx : x ∈ s) : x ∈ r := by
      have ne : x ≠ a := by
        intro eq
        subst x
        exact fresh hx
      exact rest x ne (sub x (List.mem_cons.mpr (.inr hx)))
    rw [List.length_cons, len]
    exact Nat.succ_le_succ (ih tail cover)

end Strip.Degree
