import PaletteAll
import PaletteGrid
import Strip.Nineteen

/-!
# The exact remaining coverage obligation at charge 26

The table entries and the colour contradictions are both kernel
objects. Coverage is deliberately not inferred from the table size.
The two missing colours may use different prefix lengths and sides.
-/
namespace Strip.PaletteTransfer
open Grid CornerGrid Palette18 RowLedger Incidence CapEndCost Concrete TwentyChecks
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

variable {w : Board} {T P F : Sites} {m : Nat}

/-- A listed prefix in either horizontal orientation at the given end. -/
def Hit (m : Nat) (T : Sites) (v : Bool) (d : Nat) : Prop :=
  ∃ e ∈ entries, e.missing = d ∧ ∃ u : Bool,
    ∀ x, PaletteView.inside e.width e.height x = true →
      mark m T v u (x/20) (x%20) = PaletteView.active e.mask x

theorem miss (K : Strip.Core.Critical w T) (p : LocalNine.Palette w T)
    (big : 23 ≤ w.length) (v : Bool) : ¬Hit w.length T v p.missing.val := by
  rintro ⟨e,h,eq,u,seen⟩
  obtain ⟨width,height,bad⟩ := excludes e h
  obtain ⟨view⟩ := PaletteGrid.project K p big v u _ _ _ width height seen
  rw [eq] at bad
  exact bad view

/-- A certificate checked directly against the Board and Layout definitions.
    The choice of the normalized missing colour is common to the whole board. -/
theorem avoids (L : Layout w T P F) (real : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 2 < countWord w) :
    ∃ d : Nat, (d = 0 ∨ d = 3) ∧ ∀ v, ¬Hit w.length T v d := by
  obtain ⟨p⟩ := LocalNine.palette L real many
  refine ⟨p.missing.val,?_,miss L.core p big⟩
  rcases p.allowed with h | h
  · exact .inl (congrArg Fin.val h)
  · exact .inr (congrArg Fin.val h)

/-- There are no assumptions about a solver, an encoding or its trace.
    The remaining task is to prove that the geometric search covers the
    exceptional masks, including the overlap of the two half windows. -/
def Cover : Prop :=
  ∀ (w : Board) (T P F : Sites) (v u : Bool), 23 ≤ w.length →
    (rect 18 3).minimal w → Layout w T P F → total w T = 26 →
    12 ≤ cost w T v → cost w T v ≤ 16 → ¬CapRectangle.Full w.length T v →
    EndShapeTests.mask w T v u → Hit w.length T v 0 ∧ Hit w.length T v 3

theorem reject (coverage : Cover) (big : 23 ≤ m) : ¬EndShapeTests.witness m := by
  rintro ⟨b,t,a,f,v,len,h,L,e,lo,hi,rect,⟨p⟩,u,mask⟩
  have pair := coverage b t a f v u (by omega) h L e lo hi rect mask
  apply miss L.core p (by omega) v
  rcases p.allowed with d | d
  · rw [d]
    exact pair.1
  · rw [d]
    exact pair.2

theorem upper (coverage : Cover) (big : 23 ≤ m) :
    optimum 18 3 m + 9 ≤ 12*m := by
  have cap := NoSeven.upper (j:=3) (by decide) big
  have impossible := mt (EndShapeTests.pattern big).mp (reject coverage big)
  apply Nat.le_of_not_gt
  intro eq
  apply impossible
  rw [show 12*m-8 = optimum 18 3 m by omega]
  exact (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1

theorem six_checked (coverage : Cover) : six = true :=
  six_iff.mpr fun _ l _ => upper coverage l

theorem original (coverage : Cover) :
    AnchorCheck.tests 37 = true ↔ thirteen = true ∧ single 9 23 = true := by
  rw [← TwentyChecks.original,twenty,nineteen,six_checked coverage]
  simp

theorem profile (coverage : Cover) (second : AnchorMove.Second) (low : thirteen = true) :
    Profile (gap 18) 2 3 25 6 4 :=
  Nineteen.profile second (Bool.and_eq_true_iff.mpr ⟨six_checked coverage,low⟩)

end Strip.PaletteTransfer
