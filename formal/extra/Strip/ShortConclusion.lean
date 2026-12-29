import Strip.ShortOutside
import Strip.ShortRelease
import Strip.ShortWalk
import Strip.LastFailure

/-!
# Removing two rows and obtaining the exact list of finite tests

Use the physical board, with individual pin releases on all three
parts. No external computation of an optimum enters the reduction.
-/
namespace Strip.ShortConclusion
open Grid Prune ColourRun ShortRows ShortTransfer AnchorCheck
  Concrete Widths Upper

set_option maxHeartbeats 2500000
variable {w : List (Pins 18)}

theorem shrink (h : (rect 18 3).minimal w) (tall : 127 < w.length)
    (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length+2 = w.length ∧
      countWord v + 24 = countWord w := by
  obtain ⟨T,P,F,y,D,L,_,_,B,W⟩ := CleanBand.seventeen h over tall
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

theorem smaller : Plateau.Smaller := by
  intro v h tall _ odd over _
  obtain ⟨u,g,len,e⟩ := shrink h tall over
  exact ⟨u.length,by omega,by omega,by omega,_,⟨u,rfl,g,rfl⟩,by omega⟩

/-- A constant three-colour excess from 127 onward, on odd heights. -/
theorem stable (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  apply Nat.le_antisymm _ (Plateau.step m (by omega) odd)
  have lo := (bracket m (by omega) odd).1
  by_cases base : optimum 18 3 (m+2) + 10 ≤ 12*(m+2)
  · omega
  obtain ⟨v,len,h,val⟩ := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).1
  obtain ⟨u,g,e,a⟩ := shrink h (by omega) (by omega)
  have b := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
    ⟨u,by omega,g,rfl⟩
  omega

theorem compact : tests 27 = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 := by
  rw [← Plateau.global_iff]
  exact ⟨Plateau.contract smaller,fun h => fewer (Plateau.original.mp h).1⟩

theorem original : tests 37 = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 :=
  Plateau.local_iff.trans compact

theorem reduction : AnchorMove.Second ∧ tests 27 = true ↔ FiniteTail.Formulas := by
  rw [← Plateau.reduction,Plateau.global_iff,compact]

theorem periods (two : AnchorMove.Second) (three : tests 27 = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  Plateau.periods two (Plateau.contract smaller three) B t lo odd pos even

/-- The 89 individual height and count pairs suffice for the same all-height claim. -/
theorem sparse : LastFailure.all = true ↔
    ∀ m, 23 ≤ m → m%2=1 → optimum 18 3 m = 12*m-10 :=
  LastFailure.iff28.trans compact

theorem periods89 (two : AnchorMove.Second) (three : LastFailure.all = true)
    (B t : Nat) (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  periods two (LastFailure.iff28.mp three) B t lo odd pos even

end Strip.ShortConclusion
