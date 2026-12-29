import Strip.EndBudget
import Strip.FeeGrid
import Strip.ColourRun

/-!
# Unconditional geometry and colour extraction
-/
namespace Strip.CleanBand
open Grid Prune CornerGrid RowLedger StandardRun ColourRun
set_option maxHeartbeats 2000000
variable {w : Board} {T P F : Sites} {m : Nat}

theorem interval (lay : Incidence.Layout w T P F)
    (above : 12*w.length < countWord w + 10) (len : m = 8 ∨ m = 17)
    (high : (m = 8 → 75 < w.length) ∧ (m = 17 → 127 < w.length)) :
    ∃ y, 0 < y ∧ y+m < w.length ∧ Run w T y m := by
  have tall : 75 < w.length := by
    rcases len with e|e
    · exact high.1 e
    · exact Nat.lt_trans (by decide) (high.2 e)
  obtain ⟨a,b,left,right,fit,cap⟩ := EndBudget.trim lay (by omega) above
  obtain ⟨y,p,q,ok⟩ := WordBound.run (FeeGrid.safe lay (by omega)) len high left right fit cap
  refine ⟨y,by omega,by omega,by omega,?_⟩
  intro r low hi
  have z := ok (r-y) (by omega)
  rwa [Nat.add_sub_of_le low] at z

def Found (w : Board) (m : Nat) : Prop :=
  ∃ (T P F : Sites) (y : Nat) (C : Colours w T), Incidence.Layout w T P F ∧
    0 < y ∧ y+m < w.length ∧ Band w T y m ∧ Word (k := 6) C y m
theorem extract (h : (rect 18 3).minimal w)
    (above : 12*w.length < countWord w + 10) (len : m = 8 ∨ m = 17)
    (high : (m = 8 → 75 < w.length) ∧ (m = 17 → 127 < w.length)) : Found w m := by
  have tall : 75 < w.length := by
    rcases len with e|e
    · exact high.1 e
    · exact Nat.lt_trans (by decide) (high.2 e)
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  obtain ⟨y,p,q,run⟩ := interval L above len high
  obtain ⟨C,letters⟩ := extract18 h L (by omega) run (by omega)
  exact ⟨T,P,F,y,C,L,p,q,band18 h L (by omega) run (by omega),letters⟩

theorem eight (h : (rect 18 3).minimal w)
    (above : 12*w.length < countWord w + 10) (large : 75 < w.length) : Found w 8 :=
  extract h above (.inl rfl) ⟨fun _ => large,by omega⟩

theorem seventeen (h : (rect 18 3).minimal w)
    (above : 12*w.length < countWord w + 10) (large : 127 < w.length) : Found w 17 :=
  extract h above (.inr rfl) ⟨by omega,fun _ => large⟩

end Strip.CleanBand
