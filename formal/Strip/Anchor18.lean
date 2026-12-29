import Strip.PanelEdit
import Strip.ShortWord
import Strip.Endpoint

/-!
# The 127 anchor on actual framed boards

The recurrence is unconditional. Its intercept is a separate finite
question. We also isolate the two-colour tail needed without insisting
on the individual conjectured values.
-/
namespace Strip.Anchor18
open Grid Widths Concrete AnchorCheck
set_option maxHeartbeats 2500000

theorem localRule : PanelEdit.Local := by
  intro α p X h
  exact ShortWord.shorten h

theorem shrink {w : CornerGrid.Board} (old : (rect 18 3).minimal w)
    (big : 127 < w.length) (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length + 2 = w.length ∧
      countWord v + 24 = countWord w :=
  PanelEdit.shorten localRule old big over

theorem surgery38 : AnchorMove.Surgery 37 :=
  PanelEdit.surgery localRule 37 (by decide)

theorem recurrence (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 :=
  PanelEdit.recurrence localRule m ge odd

theorem anchor (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    optimum 18 3 m + 12*127 = optimum 18 3 127 + 12*m :=
  PanelEdit.anchor localRule m ge odd

theorem grid38 : tests 37 = true ↔
    ∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10 :=
  PanelEdit.grid38 localRule

theorem both :
    AnchorMove.Second ∧ tests 37 = true ↔ FiniteTail.Formulas :=
  PanelEdit.both localRule

theorem grid28 : tests 27 = true ↔
    ∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10 :=
  Plateau.local_iff.symm.trans grid38

theorem periods (s : AnchorMove.Second) (h : tests 37 = true) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  FiniteTail.periods (FiniteTail.finite_iff.mpr (both.mp ⟨s,h⟩)) B t lo odd pos even

/-- On the tail a 6-step is exactly the two-colour increment condition. -/
theorem step_iff (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    gap 18 (m+6) = gap 18 m + 4 ↔ optimum 18 2 (m+6) = optimum 18 2 m + 68 := by
  have a := anchor m ge odd
  have b := anchor (m+6) (by omega) (by omega)
  unfold gap heightMax
  omega

theorem criterion : Profile (gap 18) 2 3 25 6 4 ↔
    (∀ m, 25 ≤ m → m < 127 → m%2 = 1 → gap 18 (m+6) = gap 18 m + 4) ∧
    (∀ m, 127 ≤ m → m%2 = 1 → optimum 18 2 (m+6) = optimum 18 2 m + 68) ∧
    Endpoint.Last := by
  rw [Endpoint.criterion]
  constructor
  · rintro ⟨s,l⟩
    exact ⟨fun m ge _ o => s m ge o,fun m ge o => (step_iff m ge o).mp (s m (by omega) o),l⟩
  · rintro ⟨a,b,l⟩
    refine ⟨?_,l⟩
    intro m ge odd
    by_cases small : m < 127
    · exact a m ge small odd
    · exact (step_iff m (by omega) odd).mpr (b m (by omega) odd)

end Strip.Anchor18
