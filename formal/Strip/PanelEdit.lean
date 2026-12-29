import Strip.PanelRead
import Strip.ChainGrid
import Strip.ShortRelease
import Strip.Plateau

/-!
# From a shorter panel to a shorter minimal conflict

All geometric hypotheses for the substitution are proved on the actual
board. A purely local statement about a 15-row panel of six ordered
pairs suffices. It does not mention a maximum or a test height.
-/
namespace Strip.PanelEdit
open Grid Prune TurnRow ColourRun ChainPanel AnchorCheck Concrete Widths
set_option maxHeartbeats 2500000

variable {w : Board} {T : List (Cell 18)} {y n m : Nat}

/-- Check the reverse implication on ordinary completions and the
forward implication on both types of single-pin release. -/
theorem replace (B : Band w T y (n+3)) (D : Colours w T) (W : Word (k:=6) D y (n+3))
    (long : 0 < n) (short : 0 < m) {Y : Panel}
    (ok : Valid D.alpha (PanelRead.phases D y) Y m)
    (same : Equivalent (PanelRead.read D y) Y n m) :
    ∃ v, (rect 18 3).minimal v ∧ v.length + n = w.length + m ∧
      countWord v + 12*n = countWord w + 12*m := by
  obtain ⟨u,s,eq,start,after⟩ := PanelRead.split D B W
  have old := PanelRead.valid D W
  have ext := ShortRelease.original B D eq start rfl
  have h := B.minimal
  rw [eq] at h
  obtain ⟨no,outside,external⟩ :=
    ChainGrid.transfer old ok same (u:=u) (s:=s) (by omega) after long short h ext
  have unused := PanelRead.absent D eq ok
  have internal := ShortRelease.internal B D eq start rfl ok same unused no outside
  refine ⟨u ++ rows Y m ++ s,BandRelease.minimal (PanelRead.palette unused) no ?_,?_,?_⟩
  · intro x d pin
    by_cases inner : u.length ≤ x.1 ∧ x.1 ≤ u.length+m
    · exact internal x d pin inner.1 inner.2
    · exact external x d pin (by omega)
  · rw [eq]
    simp only [List.length_append,ChainPanel.length]
    omega
  · rw [eq,PanelRead.mass,PanelRead.mass]
    omega

def Local : Prop :=
  ∀ {α : Fin 4} {p : Phase} {X : Panel}, Valid α p X 14 →
    ∃ Y, Valid α p Y 12 ∧ Equivalent X Y 14 12

theorem shorten (localRule : Local) (old : (rect 18 3).minimal w)
    (big : 127 < w.length) (over : 12*w.length < countWord w+10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length + 2 = w.length ∧
      countWord v + 24 = countWord w := by
  obtain ⟨T,_,_,y,D,_,_,_,B,W⟩ := CleanBand.seventeen old over big
  obtain ⟨Y,ok,same⟩ := localRule (PanelRead.valid (n:=14) D W)
  obtain ⟨v,a,b,c⟩ := replace (n:=14) (m:=12) B D W (by decide) (by decide) ok same
  exact ⟨v,a,by omega,by omega⟩

theorem surgery (localRule : Local) (r : Nat) (start : 27 ≤ r) : AnchorMove.Surgery r := by
  intro w h ge _ _ away bad _
  unfold AnchorMove.next
  split
  · obtain ⟨v,real,len,num⟩ := TurnEdit.grow h (by omega) bad
    exact ⟨countWord v,⟨v,len,real,rfl⟩,by omega⟩
  · obtain ⟨v,real,len,num⟩ := shorten localRule h (by omega) bad
    exact ⟨countWord v,⟨v,by omega,real,rfl⟩,by omega⟩

/-- No numerical upper-bound certificate is needed for this step. -/
theorem recurrence (localRule : Local) (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    optimum 18 3 (m+2) = optimum 18 3 m + 24 := by
  have a := Plateau.step m (by omega) odd
  have b := (bracket m (by omega) odd).1
  obtain ⟨w,len,h,val⟩ := (optimum_spec 18 3 (m+2) (by decide) (by decide) (by omega)).1
  by_cases bad : 12*w.length < countWord w+10
  · obtain ⟨v,real,size,num⟩ := shorten localRule h (by omega) bad
    have le := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).2 _
      ⟨v,by omega,real,rfl⟩
    omega
  · omega

theorem anchor (localRule : Local) (m : Nat) (ge : 127 ≤ m) (odd : m%2=1) :
    optimum 18 3 m + 12*127 = optimum 18 3 127 + 12*m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m = 127
    · rw [e]
    have prev := ih (m-2) (by omega) (by omega) (by omega)
    have step := recurrence localRule (m-2) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at step
    omega

theorem grid38 (localRule : Local) : tests 37 = true ↔
    ∀ m, 23 ≤ m → m%2 = 1 → optimum 18 3 m = 12*m-10 := by
  constructor
  · intro h m ge odd
    have first := Plateau.through127.mp (fewer h)
    by_cases early : m ≤ 127
    · exact (exact_iff m ge odd).mp (first _ ge early odd)
    have last := (exact_iff 127 (by decide) (by decide)).mp
      (first 127 (by decide) (by decide) (by decide))
    have late := anchor localRule m (by omega) odd
    omega
  · intro h
    exact (tests_iff _).mpr (fun m hm => by
      have a := (height 37 m).mp hm
      exact h m (by omega) (by omega))

theorem both (localRule : Local) :
    AnchorMove.Second ∧ tests 37 = true ↔ FiniteTail.Formulas := by
  refine ⟨fun h => AnchorMove.route38.mp ⟨h.1,h.2,?_⟩,fun h => ?_⟩
  · exact AnchorMove.transport 37 (by decide) (surgery localRule _ (by decide))
  · have a := AnchorMove.route38.mpr h
    exact ⟨a.1,a.2.1⟩

end Strip.PanelEdit
