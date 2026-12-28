import Strip.Tight

/-!
# Four distinct free boundary cells

At a corner either the cell is free or a member of the critical
region touches it. Such a neighbour is still on the boundary. The
four two-by-two corner boxes are disjoint when both dimensions are
at least four. The free-cell enumeration may contain duplicates.
-/

namespace Strip.Corners

open Grid Prune Cells Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}

def rim (w : List (Pins n)) (q : Cell n) : Bool :=
  q.1 == 0 || q.1 + 1 == w.length || q.2.val == 0 || q.2.val + 1 == n

theorem rim_iff (w : List (Pins n)) (q : Cell n) :
    rim w q = true ↔ Border w q := by
  simp [rim, Border, or_assoc]

private theorem corner (K : Critical w T) {F : List (Cell n)}
    (free : ∀ q, q ∈ F ↔ Free w q)
    (i j : Nat) (hi : i < w.length) (hj : j < n)
    (edgeI : i = 0 ∨ i + 1 = w.length) (edgeJ : j = 0 ∨ j + 1 = n) :
    ∃ q ∈ F.filter (rim w), q.1 ≤ i+1 ∧ i ≤ q.1+1 ∧
      q.2.val ≤ j+1 ∧ j ≤ q.2.val+1 := by
  let p : Cell n := (i, ⟨j, hj⟩)
  by_cases mark : Marked w p
  · obtain ⟨q, mem, adj⟩ := K.dominates p mark
    obtain ⟨d, step⟩ := Tight.direction adj
    unfold Tight.Step at step
    dsimp only [p] at step
    have side : Border w q := by
      unfold Border
      omega
    refine ⟨q, List.mem_filter.mpr ⟨(free q).mpr (K.sub q mem),
      (rim_iff w q).mpr side⟩, ?_⟩
    omega
  · have here : Here w p := by
      refine ⟨w[i], ?_⟩
      change w[i]? = some w[i]
      simp [hi]
    have side : Border w p := by
      unfold Border
      dsimp only [p]
      omega
    refine ⟨p, List.mem_filter.mpr ⟨(free p).mpr ⟨here, mark⟩,
      (rim_iff w p).mpr side⟩, ?_⟩
    dsimp only [p]
    omega

theorem four (K : Critical w T) (hn : 4 ≤ n) (hm : 4 ≤ w.length)
    {F : List (Cell n)} (free : ∀ q, q ∈ F ↔ Free w q) :
    4 ≤ (F.filter (rim w)).length := by
  obtain ⟨a, ha, aTop, _, aLeft, _⟩ :=
    corner K free 0 0 (by omega) (by omega) (.inl rfl) (.inl rfl)
  obtain ⟨b, hb, bTop, _, _, bRight⟩ :=
    corner K free 0 (n-1) (by omega) (by omega) (.inl rfl) (.inr (by omega))
  obtain ⟨c, hc, _, cBottom, cLeft, _⟩ :=
    corner K free (w.length-1) 0 (by omega) (by omega) (.inr (by omega)) (.inl rfl)
  obtain ⟨d, hd, _, dBottom, _, dRight⟩ :=
    corner K free (w.length-1) (n-1) (by omega) (by omega)
      (.inr (by omega)) (.inr (by omega))
  have ab : a ≠ b := by intro eq; subst b; omega
  have ac : a ≠ c := by intro eq; subst c; omega
  have ad : a ≠ d := by intro eq; subst d; omega
  have bc : b ≠ c := by intro eq; subst c; omega
  have bd : b ≠ d := by intro eq; subst d; omega
  have cd : c ≠ d := by intro eq; subst d; omega
  have nd : [a, b, c, d].Nodup := by simp [ab, ac, ad, bc, bd, cd]
  have sub (q : Cell n) (mem : q ∈ [a, b, c, d]) : q ∈ F.filter (rim w) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> assumption
  exact Degree.card_le nd sub

end Strip.Corners
