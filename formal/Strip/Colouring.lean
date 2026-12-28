import Strip.Prune

/-!
# From a cell colouring to an accepting grid walk

The initial row is the upper frame. A nonempty word has a final real row
where the bottom constraint can be checked. For an empty word the frame
would itself have to pass the bottom test, which fails at positive width.
-/

namespace Strip.Colouring

open Grid Prune

variable {n : Nat}

/-- At a fixed coordinate the prescribed colour is unique. -/
theorem unique {w : List (Pins n)} {q : Cell n} {a b : Fin 4}
    (ha : Placed w q a) (hb : Placed w q b) : a = b := by
  obtain ⟨x, rx, cx⟩ := ha
  obtain ⟨y, ry, cy⟩ := hb
  have same : x = y := Option.some.inj (rx.symm.trans ry)
  subst y
  exact Option.some.inj (cx.symm.trans cy)

/-- A prescribed cell witnesses that the board has at least one row. -/
theorem nonempty {w : List (Pins n)} {q : Cell n} {a : Fin 4}
    (ha : Placed w q a) : w ≠ [] := by
  obtain ⟨x, rx, _⟩ := ha
  intro eq
  rw [eq] at rx
  simp at rx

private theorem previous {w : List (Pins n)} {r : Nat} {b : Pins n}
    (h : w[r+1]? = some b) : ∃ a, w[r]? = some a := by
  induction w generalizing r with
  | nil => simp at h
  | cons a w ih =>
    cases r with
    | zero => exact ⟨a, by simp⟩
    | succ r =>
      obtain ⟨d, hd⟩ := ih (r := r) (by simpa using h)
      exact ⟨d, by simpa using hd⟩

private theorem final_row {w : List (Pins n)} (ne : w ≠ []) :
    ∃ r a, w.length = r+1 ∧ w[r]? = some a := by
  induction w with
  | nil => exact False.elim (ne rfl)
  | cons a w ih =>
    by_cases eq : w = []
    · subst w
      exact ⟨0, a, rfl, by simp⟩
    · obtain ⟨r, b, len, row⟩ := ih eq
      exact ⟨r+1, b, by simp [len], by simpa using row⟩

private def rows (g : Cell n → Fin 4) : Nat → Full n
  | 0 => fun _ => 1
  | r+1 => fun i => g (r, i)

/-- Cellwise agreement, proper edges and all four frame constraints
give an accepting walk for any budget on a positive-height rectangle. -/
theorem complete (j : Nat) {w : List (Pins n)} (g : Cell n → Fin 4)
    (ne : w ≠ [])
    (pin : ∀ q k, Placed w q k → g q = k)
    (edge : ∀ q r, Here w q → Here w r → Touch q r → g q ≠ g r)
    (border : ∀ q, Here w q → Border w q → g q ≠ 1) :
    (rect n j).can w := by
  have tr : Trace j w (rows g) := by
    intro r a row
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      cases r with
      | zero => exact Ne.symm (border (0, i) ⟨a, row⟩ (Or.inl rfl))
      | succ r =>
        obtain ⟨b, prev⟩ := previous row
        exact edge (r, i) (r+1, i) ⟨b, prev⟩ ⟨a, row⟩ (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · intro i k adj
      exact edge (r, i) (r, k) ⟨a, row⟩ ⟨a, row⟩ (Or.inl (Or.inr ⟨rfl, adj⟩))
    · intro i side
      exact border (r, i) ⟨a, row⟩ (Or.inr (Or.inr side))
    · intro i k colour
      exact pin (r, i) k ⟨a, row, colour⟩
  refine ⟨rows g w.length, ⟨rows g 0, fun _ => rfl,
    (trace_iff j w (rows g 0) (rows g w.length)).mpr ⟨rows g, rfl, tr, rfl⟩⟩, ?_⟩
  intro i
  obtain ⟨r, a, len, row⟩ := final_row ne
  rw [len]
  exact border (r, i) ⟨a, row⟩ (Or.inr (Or.inl len.symm))

end Strip.Colouring
