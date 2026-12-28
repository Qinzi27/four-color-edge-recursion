import Strip.Seam
import Strip.Pump

/-!
# Minimal conflicts for a whole family of framed boards

A single release in a repeated word occurs in an outer part or in
exactly one copy. The certificate contains only finite tests on A, D, Z.
The proof below lifts those tests to every positive number of copies.
Numerical witnesses in the separate archive are checked outside Lean.
-/

namespace Strip.Wide

open Grid Strip.Return

variable {Row Letter Color : Type} {M : Machine Row Letter Color}

/-- Locate the row in which exactly one pin was released. -/
theorem release_append {x y v : List Letter} (h : M.one (x ++ y) v) :
    (∃ u, M.one x u ∧ v = u ++ y) ∨ (∃ u, M.one y u ∧ v = x ++ u) := by
  obtain ⟨p, s, a, b, rel, rowEq, after⟩ := h
  rcases List.append_eq_append_iff.mp rowEq with
    ⟨t, hp, hy⟩ | ⟨t, hx, hs⟩
  · exact Or.inr ⟨t ++ (b :: s), ⟨t, s, a, b, rel, hy, rfl⟩,
      by rw [after, hp, List.append_assoc]⟩
  · cases t with
    | nil =>
      have xp : x = p := by simpa using hx
      have ya : y = a :: s := by simpa using hs.symm
      exact Or.inr ⟨b :: s, ⟨[], s, a, b, rel, ya, rfl⟩, by rw [after, xp]⟩
    | cons c t =>
      obtain ⟨ha, ht⟩ := List.cons.inj hs
      subst c
      subst s
      exact Or.inl ⟨p ++ (b :: t), ⟨p, t, a, b, rel, hx, rfl⟩,
        by simpa [List.append_assoc] using after⟩

/-- Before and after the changed copy all other D blocks are intact. -/
theorem release_copies {d v : List Letter} {k : Nat} (h : M.one (copies d k) v) :
    ∃ i j : Nat, ∃ e : List Letter, i+1+j = k ∧ M.one d e ∧
      v = copies d i ++ e ++ copies d j := by
  induction k generalizing v with
  | zero =>
    obtain ⟨p, s, a, b, _, bad, _⟩ := h
    have size := congrArg List.length bad
    simp only [copies, List.length_nil, List.length_append, List.length_cons] at size
    omega
  | succ k ih =>
    rw [copies] at h
    rcases release_append h with ⟨e, he, hv⟩ | ⟨t, ht, hv⟩
    · exact ⟨0, k, e, by omega, he, by simpa [copies] using hv⟩
    · obtain ⟨i, j, e, count, he, eq⟩ := ih ht
      refine ⟨i+1, j, e, by omega, he, ?_⟩
      rw [hv, eq, show copies d (i+1) = d ++ copies d i from rfl]
      simp only [List.append_assoc]

/-- A positive number of copies contains exactly the letters of one copy. -/
theorem mem_copies (d : List Letter) (x : Letter) (k : Nat) :
    x ∈ copies d (k+1) ↔ x ∈ d := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [show copies d (k+1+1) = d ++ copies d (k+1) from rfl, List.mem_append, ih]
    exact ⟨fun h => h.elim id id, Or.inl⟩

theorem seen_copies (M : Machine Row Letter Color) (a d z : List Letter) (k : Nat) :
    M.seen (a ++ copies d (k+1) ++ z) = M.seen (a ++ d ++ z) := by
  funext c
  apply propext
  simp only [Machine.seen, List.mem_append, mem_copies]

/-- Hypotheses refer to a finite set of possible releases within A, D or Z
when release in a single row is finite. The no-completion test is separate. -/
structure Certificate (M : Machine Row Letter Color) (a d z : List Letter) : Prop where
  palette : M.budget (M.seen (a ++ d ++ z))
  cut : Strip.Return.Cut M a d z
  head : ∀ u, M.one a u → Seam.Outer M u d z
  body : ∀ e, M.one d e → Seam.Middle M a d e z
  tail : ∀ u, M.one z u → Seam.Outer M a d u

/-- No periodicity assumption is used in the proof of minimality. -/
theorem all_minimal {a d z : List Letter} (h : Certificate M a d z) (k : Nat) :
    M.minimal (a ++ copies d (k+1) ++ z) := by
  refine ⟨?_, Strip.Return.blocked h.cut k, ?_⟩
  · rw [seen_copies]
    exact h.palette
  intro v hv
  rcases release_append hv with ⟨t, ht, eq⟩ | ⟨u, hu, eq⟩
  · rcases release_append ht with ⟨u, hu, et⟩ | ⟨w, hw, et⟩
    · rw [eq, et]
      exact Seam.outside (h.head u hu) k
    · obtain ⟨i, j, e, _, he, ew⟩ := release_copies hw
      rw [eq, et, ew]
      simpa only [List.append_assoc] using Seam.inside (h.body e he) i j
  · rw [eq]
    exact Seam.outside (h.tail u hu) k

theorem length_copies (d : List Letter) (k : Nat) :
    (copies d k).length = d.length*k := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, List.length_append, ih, Nat.mul_succ]
    omega

theorem count_append {n : Nat} (x y : List (Pins n)) :
    countWord (x ++ y) = countWord x + countWord y :=
  Pump.weight_append pinCount x y

theorem count_copies {n : Nat} (d : List (Pins n)) (k : Nat) :
    countWord (copies d k) = countWord d*k := by
  induction k with
  | zero => simp [copies, countWord]
  | succ k ih =>
    rw [copies, count_append, ih, Nat.mul_succ]
    omega

/-- Apply the finite certificate directly to the true grid maximum. -/
theorem board_lower {n j : Nat} {a d z : List (Pins n)}
    (hn : 0 < n) (hj : 0 < j) (hd : 0 < d.length)
    (h : Certificate (rect n j) a d z) (k : Nat) :
    countWord a + countWord d*(k+1) + countWord z ≤
      optimum n j (a.length + d.length*(k+1) + z.length) := by
  have pos : 0 < d.length * (k+1) := Nat.mul_pos hd (Nat.succ_pos k)
  have hm : 0 < a.length + d.length*(k+1) + z.length := by omega
  apply (optimum_spec n j _ hn hj hm).2
  refine ⟨a ++ copies d (k+1) ++ z, ?_, all_minimal h k, ?_⟩
  · rw [List.length_append, List.length_append, length_copies]
  · rw [count_append, count_append, count_copies]

end Strip.Wide
