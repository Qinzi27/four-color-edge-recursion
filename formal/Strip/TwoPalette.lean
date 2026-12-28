import Strip.Cost

/-!
# A two-colour budget on a nontrivial obstruction

Three pins suffice to make the marked part proper: a third pin can
be released away from any pair. If two distinct colours other than the
frame are absent on that part, the free cells may use them in checkerboard
order. Thus every pair of non-frame colours contains a prescribed colour.
Under budget two this identifies both colours actually used.
-/

namespace Strip.TwoPalette

open Grid Prune Cells

variable {n j : Nat} {w : List (Pins n)}

def Used (w : List (Pins n)) (a : Fin 4) : Prop :=
  ∃ q, Placed w q a

private theorem opposite {q r : Cell n} (t : Touch q r) :
    (q.1 + q.2.val) % 2 ≠ (r.1 + r.2.val) % 2 := by
  rcases t with f | f
  · rcases f with ⟨row, col⟩ | ⟨row, col⟩
    · rw [col]
      omega
    · omega
  · rcases f with ⟨row, col⟩ | ⟨row, col⟩
    · rw [col]
      omega
    · omega

/-- Every two distinct non-frame colours include at least one used colour.
This statement holds for any budget. -/
theorem hit (h : (rect n j).minimal w) (many : 2 < countWord w)
    (a b : Fin 4) (ab : a ≠ b) (af : a ≠ 1) (bf : b ≠ 1) :
    Used w a ∨ Used w b := by
  by_cases ha : Used w a
  · exact Or.inl ha
  by_cases hb : Used w b
  · exact Or.inr hb
  obtain ⟨P, _, nd, _, marks, _, count, _⟩ := Cells.enumerate w
  obtain ⟨g, ok⟩ := Cost.start h nd marks (by omega)
  have nonempty : w ≠ [] := by
    intro e
    rw [e] at many
    simp [countWord] at many
  let fill : Cell n → Fin 4 := fun q => if (q.1 + q.2.val) % 2 = 0 then a else b
  let u : Cell n → Fin 4 := fun q => if q ∈ P then g q else fill q
  have pinned (q : Cell n) (c : Fin 4) (hc : Placed w q c) : u q = c := by
    have present := (marks q).mpr ⟨c, hc⟩
    exact (show u q = g q from if_pos present).trans (ok.pin q c hc)
  have mixed (q r : Cell n) (iq : q ∈ P) (out : r ∉ P) : u q ≠ u r := by
    obtain ⟨c, hc⟩ := (marks q).mp iq
    rw [pinned q c hc, show u r = fill r from if_neg out]
    dsimp only [fill]
    split
    · exact fun e => ha ⟨q, e ▸ hc⟩
    · exact fun e => hb ⟨q, e ▸ hc⟩
  apply False.elim
  apply h.2.1
  refine Colouring.complete j u nonempty pinned ?_ ?_
  · intro q r _ _ t
    by_cases iq : q ∈ P
    · by_cases ir : r ∈ P
      · rw [show u q = g q from if_pos iq, show u r = g r from if_pos ir]
        exact ok.edge q r (Or.inl ((marks q).mp iq)) (Or.inl ((marks r).mp ir)) t
      · exact mixed q r iq ir
    · by_cases ir : r ∈ P
      · exact Ne.symm (mixed r q ir iq)
      · rw [show u q = fill q from if_neg iq, show u r = fill r from if_neg ir]
        have diff := opposite t
        dsimp only [fill]
        split <;> split <;> omega
  · intro q _ side
    by_cases iq : q ∈ P
    · rw [show u q = g q from if_pos iq]
      exact ok.border q (Or.inl ((marks q).mp iq)) side
    · rw [show u q = fill q from if_neg iq]
      dsimp only [fill]
      split
      · exact af
      · exact bf

private theorem used_pair (h : (rect n j).minimal w) (many : 2 < countWord w) :
    ∃ a b : Fin 4, a ≠ b ∧ a ≠ 1 ∧ b ≠ 1 ∧ Used w a ∧ Used w b := by
  have h02 := hit h many 0 2 (by decide) (by decide) (by decide)
  have h03 := hit h many 0 3 (by decide) (by decide) (by decide)
  have h23 := hit h many 2 3 (by decide) (by decide) (by decide)
  by_cases h0 : Used w 0
  · rcases h23 with h2 | h3
    · exact ⟨0, 2, by decide, by decide, by decide, h0, h2⟩
    · exact ⟨0, 3, by decide, by decide, by decide, h0, h3⟩
  · exact ⟨2, 3, by decide, by decide, by decide,
      h02.resolve_left h0, h03.resolve_left h0⟩

private theorem row_mem {i : Nat} {x : Pins n} (row : w[i]? = some x) : x ∈ w := by
  induction w generalizing i with
  | nil => simp at row
  | cons y w ih =>
    cases i with
    | zero =>
      have eq : y = x := by simpa using row
      exact List.mem_cons.mpr (.inl eq.symm)
    | succ i => exact List.mem_cons.mpr (.inr (ih (i := i) (by simpa using row)))

/-- Both colours occur at actual cells, and no pin has the frame colour. -/
theorem exactPair (h : (rect n 2).minimal w) (many : 2 < countWord w) :
    ∃ a b : Fin 4, a ≠ b ∧ a ≠ 1 ∧ b ≠ 1 ∧ Used w a ∧ Used w b ∧
      ∀ q c, Placed w q c → c = a ∨ c = b := by
  obtain ⟨a, b, ab, af, bf, ua, ub⟩ := used_pair h many
  obtain ⟨palette, len, contains⟩ := h.1
  have mem (c : Fin 4) (uc : Used w c) : c ∈ palette := by
    obtain ⟨q, x, row, col⟩ := uc
    exact contains c ⟨x, row_mem row, q.2, col⟩
  refine ⟨a, b, ab, af, bf, ua, ub, ?_⟩
  intro q c hc
  by_cases ca : c = a
  · exact Or.inl ca
  by_cases cb : c = b
  · exact Or.inr cb
  have nd : [c, a, b].Nodup := by simp [ca, cb, ab]
  have cover (x : Fin 4) (hx : x ∈ [c, a, b]) : x ∈ palette := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with eq | eq | eq
    · rw [eq]
      exact mem c ⟨q, hc⟩
    · rw [eq]
      exact mem a ua
    · rw [eq]
      exact mem b ub
  have big := Degree.card_le nd cover
  change 3 ≤ palette.length at big
  exact False.elim (Nat.not_lt_of_ge len big)

/-- Interface for arguments using just the two-colour restriction. -/
theorem reduce (h : (rect n 2).minimal w) (many : 2 < countWord w) :
    ∃ a b : Fin 4, a ≠ b ∧ a ≠ 1 ∧ b ≠ 1 ∧
      ∀ q c, Placed w q c → c = a ∨ c = b := by
  obtain ⟨a, b, ab, af, bf, _, _, pins⟩ := exactPair h many
  exact ⟨a, b, ab, af, bf, pins⟩

end Strip.TwoPalette
