import Strip.MaskCut
import Strip.MaskProject
import Strip.PaletteRead

/-!
# Five end exclusions imply the upper count at every height from 23

The geometry and the colour window have the same reflection and the
same occupied sites. In particular the two half budgets and the cuts
are imposed on a single mask.
-/
namespace Strip.MaskCut
open Grid CornerGrid CornerCost MaskWindow PaletteWindow EndPatterns

variable (r68 : Reject A 6 8) (r77 : Reject A 7 7)
  (r610 : Reject B 6 10) (r79 : Reject B 7 9) (r88 : Reject B 8 8)

include r68 r77 r610 r79 r88 in
theorem upper {w : Board} (real : (rect 18 3).minimal w) (big : 23 ≤ w.length) :
    countWord w + 9 ≤ 12*w.length := by
  apply Nat.le_of_not_gt
  intro above
  have many : 4 < countWord w := by omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout real (by omega)
  have eq := RowLedger.identity L
  obtain ⟨v,bad⟩ := alternatives L real big (by omega)
  obtain ⟨u,_,_,_,_,cheap,expensive⟩ := LocalNine.split L real big many v
  obtain ⟨p⟩ := LocalNine.palette L real (by omega)
  obtain ⟨C,Z,R,H,V,rules⟩ := PaletteWindow.project L.core p big v u
  have reject {mode : Bits → Prop} {a b : Nat} (cut : Reject mode a b)
      (budgets : LocalNine.half (mark w.length T v u) ≤ a ∧
        LocalNine.half (mark w.length T v (!u)) ≤ b)
      (shape : mode (bits w.length T v u)) : False :=
    cut _ _ C Z R H V (MaskWindow.valid L real big many v u budgets.1 budgets.2)
      shape rules p.allowed
  rcases bad with ⟨sm,no⟩|⟨sm,no⟩|⟨_,sm,shape⟩
  · exact no (quiet13 L real big many v sm)
  · have cond := caseA v u no
    rcases cheap sm with h|h
    · exact reject r68 h cond
    · exact reject r77 h cond
  · have cond := caseB v u shape
    rcases expensive sm with h|h|h
    · exact reject r610 h cond
    · exact reject r79 h cond
    · exact reject r88 h cond

include r68 r77 r610 r79 r88 in
theorem bound (m : Nat) (big : 23 ≤ m) : optimum 18 3 m + 9 ≤ 12*m := by
  obtain ⟨w,len,real,best⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  have cap := upper r68 r77 r610 r79 r88 real (by omega)
  omega

end Strip.MaskCut
