import Strip.Core

/-!
# Connectivity of the critical free region

A partition with no internal edge across it would allow two single-hole
colourings to be spliced. Both colourings already agree on every pin.
This gives a cut characterization, finite walks, and interval projections
onto the two coordinate axes.
-/

namespace Strip.Connected

open Grid Prune Cells Cost Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}

/-- Every partition with witnesses on both sides has an edge in the region. -/
theorem crossing (K : Critical w T) (Q : Cell n → Prop) {a b : Cell n}
    (ha : a ∈ T) (hb : b ∈ T) (qa : Q a) (qb : ¬ Q b) :
    ∃ x y, x ∈ T ∧ y ∈ T ∧ Q x ∧ ¬ Q y ∧ Touch x y := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨f, left⟩ := K.drop b hb
  obtain ⟨g, right⟩ := K.drop a ha
  let A : Cell n → Prop := fun x => x ∈ T ∧ Q x
  let u : Cell n → Fin 4 := fun x => if A x then f x else g x
  have pin (x : Cell n) (c : Fin 4) (hc : Placed w x c) : u x = c := by
    have out : ¬ A x := fun h => (K.sub x h.1).2 ⟨c, hc⟩
    exact (show u x = g x from if_neg out).trans (right.pin x c hc)
  have onLeft (x : Cell n) (hx : A x) : Inside w (T.erase b) x := by
    have ne : x ≠ b := fun e => qb (e ▸ hx.2)
    exact (other K hb x).mpr ⟨Or.inr hx.1, ne⟩
  have onRight (x : Cell n) (ix : Inside w T x) (hx : ¬ A x) :
      Inside w (T.erase a) x := by
    have ne : x ≠ a := fun e => hx (e.symm ▸ (show A a from ⟨ha, qa⟩))
    exact (other K ha x).mpr ⟨ix, ne⟩
  have fromLeft (x y : Cell n) (hx : A x) (iy : Inside w T y)
      (adj : Touch x y) : u x ≠ u y := by
    have across : Inside w (T.erase b) y ∧ u y = f y := by
      rcases iy with mark | mem
      · obtain ⟨c, hc⟩ := mark
        exact ⟨Or.inl ⟨c, hc⟩, (pin y c hc).trans (left.pin y c hc).symm⟩
      · have hy : A y := by
          refine ⟨mem, ?_⟩
          exact Classical.byContradiction (fun ny => no ⟨x, y, hx.1, mem, hx.2, ny, adj⟩)
        exact ⟨onLeft y hy, if_pos hy⟩
    rw [show u x = f x from if_pos hx, across.2]
    exact left.edge x y (onLeft x hx) across.1 adj
  apply K.bad u
  refine ⟨pin, ?_, ?_⟩
  · intro x y ix iy adj
    by_cases hx : A x
    · exact fromLeft x y hx iy adj
    by_cases hy : A y
    · exact Ne.symm (fromLeft y x hy ix (Core.flip adj))
    rw [show u x = g x from if_neg hx, show u y = g y from if_neg hy]
    exact right.edge x y (onRight x ix hx) (onRight y iy hy) adj
  · intro x ix side
    by_cases hx : A x
    · rw [show u x = f x from if_pos hx]
      exact left.border x (onLeft x hx) side
    · rw [show u x = g x from if_neg hx]
      exact right.border x (onRight x ix hx) side

/-- Finite walks from a fixed cell with every vertex in T. -/
inductive Reach (T : List (Cell n)) (a : Cell n) : Cell n → Prop where
  | stay : a ∈ T → Reach T a a
  | step {x y : Cell n} : Reach T a x → y ∈ T → Touch x y → Reach T a y

theorem reachable (K : Critical w T) {a b : Cell n} (ha : a ∈ T) (hb : b ∈ T) :
    Reach T a b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_, _, _, hy, walk, stop, adj⟩ := crossing K (Reach T a) ha hb (.stay ha) no
  exact stop (.step walk hy adj)

/-- A row separating two members of the critical region meets the region. -/
theorem rows (K : Critical w T) {a b : Cell n} (ha : a ∈ T) (hb : b ∈ T)
    (i : Nat) (lo : a.1 ≤ i) (hi : i ≤ b.1) : ∃ z ∈ T, z.1 = i := by
  by_cases eq : a.1 = i
  · exact ⟨a, ha, eq⟩
  obtain ⟨x, y, _, hy, low, high, adj⟩ :=
    crossing K (fun p => p.1 < i) ha hb (by omega) (by omega)
  refine ⟨y, hy, ?_⟩
  change x.1 < i at low
  change ¬ y.1 < i at high
  rcases adj with (⟨r, _⟩ | ⟨r, _⟩) | (⟨r, _⟩ | ⟨r, _⟩) <;> omega

/-- The column projection has the same no-gap property. -/
theorem cols (K : Critical w T) {a b : Cell n} (ha : a ∈ T) (hb : b ∈ T)
    (i : Nat) (lo : a.2.val ≤ i) (hi : i ≤ b.2.val) : ∃ z ∈ T, z.2.val = i := by
  by_cases eq : a.2.val = i
  · exact ⟨a, ha, eq⟩
  obtain ⟨x, y, _, hy, low, high, adj⟩ :=
    crossing K (fun p => p.2.val < i) ha hb (by omega) (by omega)
  refine ⟨y, hy, ?_⟩
  change x.2.val < i at low
  change ¬ y.2.val < i at high
  rcases adj with (⟨_, c⟩ | ⟨_, c⟩) | (⟨_, c⟩ | ⟨_, c⟩)
  · rw [c] at low
    omega
  · omega
  · rw [c] at high
    omega
  · omega

end Strip.Connected
