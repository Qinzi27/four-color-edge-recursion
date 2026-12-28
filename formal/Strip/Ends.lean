import Strip.Allocation

/-!
# Boundary pairs and rows with no tree cells

The two copies of the fee of a loose cell are different tokens. A
wholly loose row sends the copies at columns zero and one to opposite
neighbours, and always keeps the copies at column two. A fully pinned
middle row forces one such lender by connectedness of the tree.
-/

namespace Strip.Ends

open Grid Prune Cells Allocation

variable {n : Nat} {w : Board n} {T : List (Point n)} {r s : Nat}

private theorem twins {x : Point n} (h : Loose w T x)
    (pay : ∀ b : Bool, owner w T (.loose x b) = r) : Pays w T r :=
  own (a := .loose x false) (b := .loose x true) (by simp) h h (pay false) (pay true)

/-- A nonempty loose part pays at least two units on its own row.
On a wholly loose row, column two is always retained. -/
theorem loose (hn : 4 ≤ n) {r : Nat}
    (existsU : ∃ i, Loose w T (r,i)) : Pays w T r := by
  by_cases empty : EmptyRow w T r
  · apply twins (empty ⟨2, by omega⟩)
    intro b
    simp [owner, empty]
  · obtain ⟨i, u⟩ := existsU
    apply twins u
    intro b
    simp [owner, empty]

/-- Any cell more than one row away from all tree cells is loose.
A pin there would contradict domination by the critical region. -/
private theorem farRow (K : Core.Critical w T) (hr : r < w.length)
    (far : ∀ p, p ∈ T → p.1 + 1 < r ∨ r + 1 < p.1) : EmptyRow w T r := by
  intro i
  refine ⟨⟨Band.existsCell hr i, ?_⟩, ?_⟩
  · intro pin
    obtain ⟨p, hp, adj⟩ := K.dominates _ pin
    have dist := far p hp
    rcases adj with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  · intro tree
    have dist := far (r,i) tree
    omega

/-- A row consisting solely of pins separates the rectangle into two
parts. If any tree cell lies above it, all tree cells lie above it.
Otherwise they all lie below. In either case the opposite adjacent
row is wholly loose and the appropriate loan belongs to r. -/
theorem allPins (hn : 4 ≤ n) {r : Nat} (K : Core.Critical w T) (low : 2 ≤ r)
    (high : r+2 < w.length) (onlyPins : ∀ i, Marked w (r,i)) : Pays w T r := by
  have miss (p : Point n) (hp : p ∈ T) : p.1 ≠ r := by
    obtain ⟨j, i⟩ := p
    change j ≠ r
    rintro rfl
    exact (K.sub _ hp).2 (onlyPins i)
  by_cases above : ∃ x ∈ T, x.1 < r
  · obtain ⟨x, hx, small⟩ := above
    have empty : EmptyRow w T (r+1) := by
      apply farRow K (by omega)
      intro p hp
      by_cases le : r ≤ p.1
      · obtain ⟨q, hq, eq⟩ := Connected.rows K hx hp r (by omega) le
        exact False.elim (miss q hq eq)
      · omega
    apply twins (empty ⟨0, by omega⟩)
    intro b
    simp [owner, empty]
  · have empty : EmptyRow w T (r-1) := by
      apply farRow K (by omega)
      intro p hp
      have ge : ¬ p.1 < r := fun h => above ⟨p, hp, h⟩
      have ne := miss p hp
      omega
    apply twins (empty ⟨1, by omega⟩)
    intro b
    have eq : r-1+1 = r := by omega
    simp [owner, empty, eq]

private theorem nearby (hm : 5 ≤ w.length) (endRow : r = 0 ∨ r+1 = w.length)
    (a : s ≤ r+1) (b : r ≤ s+1) : zone w s = zone w r := by
  rcases endRow with top | bot
  · have hs : s ≤ 1 := by omega
    have hr : r ≤ 1 := by omega
    simp [zone, hs, hr]
  · have hs : ¬ s ≤ 1 := by omega
    have hr : ¬ r ≤ 1 := by omega
    have sl : w.length ≤ s+2 := by omega
    have rl : w.length ≤ r+2 := by omega
    simp [zone, hs, hr, sl, rl]

private theorem inZone (paid : Pays w T r) (e : zone w s = zone w r) : Pays w T s := by
  obtain ⟨a, b, ne, va, vb, ea, eb⟩ := paid
  exact ⟨a, b, ne, va, vb, ea.trans e.symm, eb.trans e.symm⟩

/-- A neighbour of a true corner stays on the rim and in the same
two-row group. Its column is within one step of that corner. -/
private theorem rimStep {i : Fin n} {x : Point n} (hm : 5 ≤ w.length)
    (endRow : r = 0 ∨ r+1 = w.length) (edge : i.val = 0 ∨ i.val+1 = n)
    (adj : Touch (r,i) x) :
    Border w x ∧ zone w x.1 = zone w r ∧ x.2.val ≤ i.val+1 ∧ i.val ≤ x.2.val+1 := by
  obtain ⟨d, step⟩ := Tight.direction adj
  unfold Tight.Step at step
  dsimp only at step
  refine ⟨?_, nearby hm endRow (by omega) (by omega), ?_, ?_⟩
  · unfold Border
    omega
  · omega
  · omega

private theorem boundary (hn : 4 ≤ n) (K : Core.Critical w T) (hm : 5 ≤ w.length)
    (endRow : r = 0 ∨ r+1 = w.length) : Pays w T r := by
  have hr : r < w.length := by omega
  by_cases has : ∃ i, Loose w T (r,i)
  · exact loose hn has
  have corner (i : Fin n) (side : i.val = 0 ∨ i.val+1 = n) : Marked w (r,i) := by
    apply Classical.byContradiction
    intro free
    apply has
    exact ⟨i, ⟨Band.existsCell hr i, free⟩,
      fun h => Tight.noCorner K h ⟨endRow, side⟩⟩
  obtain ⟨x, hx, ax⟩ := K.dominates _ (corner ⟨0, by omega⟩ (Or.inl rfl))
  obtain ⟨y, hy, ay⟩ := K.dominates _ (corner ⟨n-1, by omega⟩ (Or.inr (show n-1+1 = n by omega)))
  obtain ⟨sx, ex, left, _⟩ := rimStep (i := ⟨0, by omega⟩) hm endRow (Or.inl rfl) ax
  obtain ⟨sy, ey, _, right⟩ := rimStep (i := ⟨n-1, by omega⟩) hm endRow (Or.inr (show n-1+1 = n by omega)) ay
  change x.2.val ≤ 0+1 at left
  change n-1 ≤ y.2.val+1 at right
  have ne : x ≠ y := by intro eq; subst y; omega
  exact ⟨.rim x, .rim y, by simp [ne], ⟨hx, sx⟩, ⟨hy, sy⟩, ex, ey⟩

theorem top (hn : 4 ≤ n) (K : Core.Critical w T) (hm : 5 ≤ w.length) : Pays w T 1 :=
  inZone (boundary hn K hm (r := 0) (Or.inl rfl))
    (nearby hm (Or.inl rfl) (by omega) (by omega))

theorem bottom (hn : 4 ≤ n) (K : Core.Critical w T) (hm : 5 ≤ w.length) :
    Pays w T (w.length-2) := by
  have bot : w.length-1+1 = w.length := by omega
  exact inZone (boundary hn K hm (r := w.length-1) (Or.inr bot))
    (nearby hm (Or.inr bot) (by omega) (by omega))

end Strip.Ends
