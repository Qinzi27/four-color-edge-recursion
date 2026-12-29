import Strip.LongLight
import Strip.LongQuiet
import Strip.LongCharge
import Strip.SharpMiddle

/-!
# The three-colour tail is affine from odd height 81

For contraction, read nineteen rows inward at each end. Either the first
eleven rows already pay fourteen units, or absence of a clean band forces
a horizontal edge in the next eight rows. Its row pays two further units.
A twenty-two-row interval in the middle must also pay two.
-/
namespace Strip.LongStrip
open Grid Prune Cells CornerGrid StandardRun Incidence RowLedger
  CapEndCost EndPatterns AnchorCheck ColourRun ShortRows ShortTransfer
set_option maxHeartbeats 2800000
variable {w : Board} {T P F : Sites}

theorem reach (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 82 ≤ w.length) (many : 4 < countWord w)
    (miss : ¬ ∃ y, 0 < y ∧ y+17 < w.length ∧ Run w T y 17)
    (v : Bool) (small : cost w T v ≤ 13) :
    ∃ i, 12 ≤ i ∧ i ≤ 19 ∧ ∃ x z : Cell 18, x.1 = yAt w.length v i ∧
      z.1 = yAt w.length v i ∧ x ≠ z ∧ 0 < TurnFee.sharp w T x ∧
      0 < TurnFee.sharp w T z := by
  apply Classical.byContradiction
  intro no
  have calm := quiet13 L h (by omega) many v small
  have pattern := LongQuiet.straight L (by omega) calm (by
    intro i l r a b adj first second
    obtain ⟨p,q,ne,_,_,u,t⟩ := SixCuts.twoInRow L adj first second
    exact no ⟨i,l,r,(_,p),(_,q),rfl,rfl,by simp [ne],u,t⟩)
  apply miss
  let y := if v then w.length-18 else 1
  have size : 0 < y ∧ y+17 < w.length := by unfold y; split <;> omega
  refine ⟨y,size.1,size.2,by omega,?_⟩
  intro r lo hi
  apply FreeRows.vertical L (by omega) (by omega)
  intro s l u c
  let i := if v then w.length-s else s+1
  have range : 1 ≤ i ∧ i ≤ 19 ∧ yAt w.length v i = s := by
    cases v <;> simp [i,y,yAt] at lo hi ⊢ <;> omega
  exact range.2.2 ▸ pattern i range.1 range.2.1 c

theorem seventeen (h : (rect 18 3).minimal w) (big : 82 ≤ w.length)
    (over : 12*w.length < countWord w+10) : CleanBand.Found w 17 := by
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have present : ∃ y, 0 < y ∧ y+17 < w.length ∧ Run w T y 17 := by
    apply Classical.byContradiction
    intro miss
    have id := RowLedger.identity L
    have bill := LongCharge.full L big (floorCap L h (by omega) (by omega))
      (reach L h big (by omega) miss) (LongLight.double L (by omega) miss)
    omega
  obtain ⟨y,lo,hi,run⟩ := present
  obtain ⟨D,W⟩ := extract18 h L (by omega) run (by omega)
  exact ⟨T,P,F,y,D,L,lo,hi,band18 h L (by omega) run (by omega),W⟩

theorem grow (h : (rect 18 3).minimal w) (big : 48 ≤ w.length)
    (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length = w.length+2 ∧ countWord v = countWord w+24 := by
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have present : ∃ y, 0 < y ∧ y+8 < w.length ∧ Run w T y 8 :=
    Classical.byContradiction fun miss => (Nat.not_lt_of_ge big)
      (SharpMiddle.short L h (by omega) over miss)
  obtain ⟨y,lo,hi,run⟩ := present
  obtain ⟨D,W⟩ := extract18 h L (by omega) run (by omega)
  have B := band18 h L (by omega) run (by omega)
  obtain ⟨u,t,p,q,A,eq,surr⟩ := TurnEdit.locate (w := w) ⟨T,P,F,y,D,L,lo,hi,B,W⟩
  subst w
  exact ⟨_,TurnEdit.insert A h surr (by omega),TurnEdit.sizes A u t⟩

theorem step (m : Nat) (ge : 49 ≤ m) (odd : m%2=1) :
    optimum 18 3 m + 24 ≤ optimum 18 3 (m+2) := by
  have low := (bracket (m+2) (by omega) (by omega)).1
  by_cases ok : optimum 18 3 m + 10 ≤ 12*m
  · omega
  obtain ⟨w,len,h,val⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  obtain ⟨v,new,size,count⟩ := grow h (by omega) (by omega)
  have best := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).2 _
    ⟨v,by omega,new,rfl⟩
  omega
theorem shrink (h : (rect 18 3).minimal w) (tall : 81 < w.length)
    (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length+2 = w.length ∧
      countWord v + 24 = countWord w := by
  obtain ⟨T,P,F,y,D,L,_,_,B,W⟩ := seventeen h tall over
  obtain ⟨k,K⟩ := shorten W
  obtain ⟨u,t,eq,len,_⟩ := ShortWalk.shape B W
  have old : (rect 18 3).minimal (u ++ before D y ++ t) := eq ▸ h
  have sz := ShortWalk.sizes W K u t
  have new : (rect 18 3).minimal (u ++ after D y k ++ t) := by
    refine ShortOutside.minimal old (ShortWalk.transfer W K) (ShortWalk.budget B W K eq) ?_
    intro no p c pin lo hi
    have width : (after D y k).length = 13 := size _ _ _
    exact ShortRelease.internal B W K eq len no p c pin (by omega) (by omega)
  exact ⟨_,new,sz.1.trans (congrArg List.length eq.symm),
    sz.2.trans (congrArg countWord eq.symm)⟩

theorem stable (m : Nat) (ge : 81 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  apply Nat.le_antisymm _ (step m (by omega) odd)
  have lo := (bracket m (by omega) odd).1
  by_cases base : optimum 18 3 (m+2) + 10 ≤ 12*(m+2)
  · omega
  obtain ⟨v,len,h,val⟩ := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).1
  obtain ⟨u,g,e,a⟩ := shrink h (by omega) (by omega)
  have b := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
    ⟨u,by omega,g,rfl⟩
  omega

end Strip.LongStrip
