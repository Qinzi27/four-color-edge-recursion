import Strip.Chart

/-!
# A dry internal row and an adjacent internal row

Dry means that every cell is a pin or a tree cell and no two tree
cells in the row touch. The side condition below concerns only the
columns immediately next to a side tree. It is empty if the row has
no side trees.
-/

namespace Strip.Band

open Grid Prune Cells Cost Strip.Core Chart

def Next (r s : Nat) : Prop := r+1 = s ∨ s+1 = r

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {y z t : Nat} {i j k : Fin n}

def Near (i j : Fin n) : Prop := Next i.val j.val
def Mid (w : List (Pins n)) (r : Nat) : Prop := 0 < r ∧ r+1 < w.length
def Centre (i : Fin n) : Prop := 0 < i.val ∧ i.val+1 < n

structure Dry (w : List (Pins n)) (T : List (Cell n)) (y : Nat) : Prop where
  mid : Mid w y
  fill : ∀ i, Inside w T (y,i)
  sep : ∀ i j, (y,i) ∈ T → Near i j → (y,j) ∉ T
  someTree : ∃ i, (y,i) ∈ T

def Guard (T : List (Cell n)) (y z : Nat) : Prop :=
  ∀ i j, (y,i) ∈ T → Near i j → (z,j) ∈ T → Centre i

/-- Geometry of a pair before a guard has been imposed at either side. -/
structure WeakPair (w : List (Pins n)) (T : List (Cell n)) (y z : Nat) : Prop where
  dry : Dry w T y
  step : Next y z
  mid : Mid w z

structure Pair (w : List (Pins n)) (T : List (Cell n)) (y z : Nat) : Prop where
  dry : Dry w T y
  step : Next y z
  mid : Mid w z
  guard : Guard T y z

theorem nextFlip (yz : Next y z) : Next z y := yz.elim Or.inr Or.inl

theorem nearFlip (ij : Near i j) : Near j i := ij.elim Or.inr Or.inl

theorem row (r : Nat) (ij : Near i j) : Touch (r,i) (r,j) := by
  rcases ij with h | h
  · exact Or.inl (Or.inr ⟨rfl, h⟩)
  · exact Or.inr (Or.inr ⟨rfl, h⟩)

theorem col (yz : Next y z) (i : Fin n) : Touch (y,i) (z,i) := by
  rcases yz with h | h
  · exact Or.inl (Or.inl ⟨h, rfl⟩)
  · exact Or.inr (Or.inl ⟨h, rfl⟩)

theorem splitTouch {p : Cell n} (h : Touch (y,i) p) :
    (∃ r, Next y r ∧ p = (r,i)) ∨ (∃ j, Near i j ∧ p = (y,j)) := by
  rcases p with ⟨a,b⟩
  rcases h with (⟨e,f⟩ | ⟨e,f⟩) | (⟨e,f⟩ | ⟨e,f⟩)
  · exact Or.inl ⟨a, Or.inl e, Prod.ext rfl (Eq.symm f)⟩
  · exact Or.inr ⟨b, Or.inl f, Prod.ext (Eq.symm e) rfl⟩
  · exact Or.inl ⟨a, Or.inr e, Prod.ext rfl f⟩
  · exact Or.inr ⟨b, Or.inr f, Prod.ext e rfl⟩

theorem diffRow (yz : Next y z) (i j : Fin n) : (y,i) ≠ (z,j) := by
  intro eq
  have f : y = z := congrArg Prod.fst eq
  unfold Next at yz
  omega

theorem diffCol (y z : Nat) (ij : Near i j) : (y,i) ≠ (z,j) := by
  intro eq
  have f : i = j := congrArg Prod.snd eq
  unfold Near Next at ij
  omega

theorem existsCell (hy : y < w.length) (i : Fin n) : Here w (y,i) := by
  refine ⟨w[y], ?_⟩
  change w[y]? = some w[y]
  simp [hy]

theorem insideCell (hy : Mid w y) (ci : Centre i) : ¬ Border w (y,i) := by
  unfold Mid at hy
  unfold Centre at ci
  simp only [Border]
  omega

theorem beyond (y : Nat) (hz : Mid w z) :
    ∃ t, Next z t ∧ t ≠ y ∧ t < w.length := by
  unfold Mid at hz
  unfold Next
  by_cases h : y+1 = z
  · exact ⟨z+1, Or.inl rfl, by omega, by omega⟩
  · exact ⟨z-1, Or.inr (by omega), by omega, by omega⟩

theorem pinNext (R : Dry w T y) (hi : (y,i) ∈ T) (ij : Near i j) :
    Marked w (y,j) :=
  (R.fill j).resolve_right (R.sep i j hi ij)

/-- Every vertical neighbour of an internal centre is a tree cell.
Both vertical labels lie outside the prescribed palette. -/
theorem liftCentre (D : Data w T) (R : Dry w T y) (hi : (y,i) ∈ T)
    (ci : Centre i) (yz : Next y z) :
    (z,i) ∈ T ∧ ¬ Pal D (D.L (y,i) (z,i)) := by
  have side := insideCell R.mid ci
  have forcedVertical (avoid : Fin 4) :
      ∃ r, Next y r ∧ (r,i) ∈ T ∧ ¬ Pal D (D.L (y,i) (r,i)) ∧
        D.L (y,i) (r,i) ≠ avoid := by
    obtain ⟨q, tq, adj, off, ne⟩ := spare D hi side avoid
    rcases splitTouch adj with ⟨r, yr, rfl⟩ | ⟨j, ij, rfl⟩
    · exact ⟨r, yr, tq, off, ne⟩
    · exact False.elim (R.sep i j hi ij tq)
  obtain ⟨r, yr, tr, off, _⟩ := forcedVertical 1
  obtain ⟨s, ys, ts, off', ne⟩ := forcedVertical (D.L (y,i) (r,i))
  have sr : s ≠ r := by intro e; subst s; exact ne rfl
  have casesZ : z = r ∨ z = s := by unfold Next at yz yr ys; omega
  rcases casesZ with rfl | rfl
  · exact ⟨tr, off⟩
  · exact ⟨ts, off'⟩

/-- The two pins flanking a centre have opposite prescribed colours. -/
theorem otherPin (D : Data w T) (R : Dry w T y)
    (hi : (y,i) ∈ T) (ij : Near i j) (ik : Near i k) (kj : k ≠ j)
    {c d : Fin 4} (hc : Placed w (y,j) c) (hd : Pal D d) (cd : c ≠ d) :
    Placed w (y,k) d := by
  obtain ⟨e, he⟩ := pinNext R hi ik
  rcases third D (D.pins _ _ hc) hd cd (D.pins _ _ he) with rfl | rfl
  · exact False.elim (kj (congrArg Prod.snd (Tight.pins D.core hi he hc (row y ik) (row y ij))))
  · exact he

end Strip.Band
