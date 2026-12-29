import Strip.RampPath

/-!
# Stationary columns in a fourteen-step path

Split at each interior column which never moves. The two smaller paths
can be edited independently because that column keeps a fixed value.
When the endpoints saturate the distance bound, the middle rows are
forced and two redundant steps can be removed directly. Only strict
inequalities and fully moving interiors need the short-path construction.
-/
namespace Strip.ShortSplit
open RampPath HeightRamp
set_option maxHeartbeats 2200000

variable {p : Phase} {q i : Nat} {A B : Int} {X : Panel}

def Core : Prop :=
  ∀ (p : Phase) (q : Nat) (B : Int) (X : Panel), 2 ≤ q → q ≤ 5 →
    -(q:Int) < B → B < q → Band p q 0 B 0 14 X →
    ∃ Y, Band p q 0 B 0 12 Y ∧
      (∀ i, i ≤ q → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
      ∀ i, 0 < i → i < q → Changes Y 12 i

def Short (p : Phase) (q : Nat) (A B : Int) (X : Panel) : Prop :=
  ∃ Y, Band p q A B 0 12 Y ∧
    (∀ i, i ≤ q → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
    ∀ i, i ≤ q → (Changes X 14 i ↔ Changes Y 12 i)

/-- A horizontal cut in time. The old rows 5,6,7 agree in all columns.
The shifted suffix thus starts at time 5 with the same joint row. -/
theorem flat (h : Band p q A B 0 14 X)
    (same : ∀ i, i ≤ q → X 5 i = X 6 i ∧ X 5 i = X 7 i) :
    Short p q A B X := by
  have pre : Band p q A B 0 5 X :=
    ⟨h.toLegal.restrict (by omega) (by omega),
      fun t lo hi => h.left t lo (by omega),fun t lo hi => h.right t lo (by omega)⟩
  let Y := stitch 5 X (shift 14 12 X)
  have result : Band p q A B 0 12 Y :=
    pre.paste (h.suffix (by decide) (by decide)) (fun i ix => (same i ix).2)
  have before (t i : Nat) (le : t ≤ 5) : Y t i = X t i := if_pos le
  have after (t i : Nat) (le : 5 ≤ t) (ix : i ≤ q) : Y t i = X (t+2) i := by
    by_cases e : t = 5
    · subst t; exact (same i ix).2
    simp only [Y,stitch,if_neg (show ¬ t ≤ 5 by omega),shift,show t+14-12=t+2 by omega]
  refine ⟨Y,result,fun i _ => ⟨rfl,rfl⟩,?_⟩
  intro i ix
  constructor
  · intro change
    apply Classical.byContradiction
    intro stable
    have all (t : Nat) (le : t ≤ 14) : X t i = X 0 i := by
      by_cases small : t ≤ 5
      · rw [←before t i small]
        exact constant_of_no_change stable t (by omega)
      by_cases e : t = 6
      · subst t
        rw [←(same i ix).1]
        exact constant_of_no_change stable 5 (by decide)
      have r := constant_of_no_change stable (t-2) (by omega)
      rw [after _ _ (by omega) ix,show t-2+2=t by omega] at r
      exact r
    obtain ⟨t,lt,diff⟩ := change
    exact diff ((all _ (by omega : t ≤ 14)).trans (all _ lt).symm)
  · intro change
    apply Classical.byContradiction
    intro stable
    have all (t : Nat) (le : t ≤ 12) : Y t i = X 0 i := by
      by_cases small : t ≤ 5
      · rw [before t i small]
        exact constant_of_no_change stable t (by omega)
      rw [after t i (by omega) ix]
      exact constant_of_no_change stable (t+2) (by omega)
    obtain ⟨t,lt,diff⟩ := change
    exact diff ((all _ (by omega : t ≤ 12)).trans (all _ lt).symm)

/-- An even translation or its odd reflected analogue preserves all
lattice constraints, including the sign of the two-unit horizontal jump. -/
private def norm (A x : Int) := if A%2 = 0 then x-A else A-x
private def undo (A z : Int) := if A%2 = 0 then z+A else A-z
private theorem back (A x : Int) : undo A (norm A x) = x := by
  simp only [norm,undo]; split <;> omega

private theorem convert (h : Band p q A B 0 14 X) :
    Band p q 0 (norm A B) 0 14 (fun t i => norm A (X t i)) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t i lo hi ix
    have e := h.hor t i lo hi ix
    unfold H at e ⊢
    unfold norm
    split <;> omega
  · intro t i lo hi ix
    obtain ⟨l,r,f⟩ := h.ver t i lo hi ix
    unfold V norm
    split <;> exact ⟨by omega,by omega,fun x => by rw [f x]⟩
  · intro t lo hi
    rw [h.left t lo hi]
    unfold norm
    split <;> omega
  · intro t lo hi
    rw [h.right t lo hi]

private theorem reverse {Y : Panel} (h : Band p q 0 (norm A B) 0 12 Y) :
    Band p q A B 0 12 (fun t i => undo A (Y t i)) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t i lo hi ix
    have e := h.hor t i lo hi ix
    unfold H at e ⊢
    unfold undo
    split <;> omega
  · intro t i lo hi ix
    obtain ⟨l,r,f⟩ := h.ver t i lo hi ix
    unfold V undo
    split <;> exact ⟨by omega,by omega,fun x => by rw [f x]⟩
  · intro t lo hi
    rw [h.left t lo hi]
    unfold undo
    split <;> omega
  · intro t lo hi
    rw [h.right t lo hi,back]

theorem moving (core : Core) (h : Band p q A B 0 14 X) (low : 2 ≤ q) (high : q ≤ 5)
    (strict : A-q < B ∧ B < A+q)
    (interior : ∀ i, 0 < i → i < q → Changes X 14 i) : Short p q A B X := by
  obtain ⟨Y,band,ends,all⟩ := core p q (norm A B) _ low high
    (by unfold norm; split <;> omega) (by unfold norm; split <;> omega) (convert h)
  let Z := fun t i => undo A (Y t i)
  have ok : Band p q A B 0 12 Z := reverse band
  refine ⟨Z,ok,?_,?_⟩
  · intro i ix
    simp only [Z,←(ends i ix).1,←(ends i ix).2,back,and_self]
  intro i ix
  by_cases l : i = 0
  · subst i
    constructor
    · rintro ⟨t,lt,diff⟩
      exact False.elim (diff ((h.left t (by omega) (by omega)).trans (h.left _ (by omega) lt).symm))
    · rintro ⟨t,lt,diff⟩
      exact False.elim (diff ((ok.left t (by omega) (by omega)).trans (ok.left _ (by omega) lt).symm))
  by_cases r : i = q
  · subst i
    constructor
    · rintro ⟨t,lt,diff⟩
      exact False.elim (diff ((h.right t (by omega) (by omega)).trans (h.right _ (by omega) lt).symm))
    · rintro ⟨t,lt,diff⟩
      exact False.elim (diff ((ok.right t (by omega) (by omega)).trans (ok.right _ (by omega) lt).symm))
  refine ⟨?_,fun _ => interior i (by omega) (by omega)⟩
  intro _
  obtain ⟨t,lt,diff⟩ := all i (by omega) (by omega)
  refine ⟨t,lt,?_⟩
  unfold Z undo
  split <;> omega

/-- Join the independently shortened parts. The common column k has a
fixed height throughout and thus agrees at every row of both edits. -/
private theorem join {k : Nat} (lt : k < q) {D : Int}
    (a : Short p k A D X)
    (b : Short (fun i => p (k+i)) (q-k) D B (fun t i => X t (k+i))) :
    Short p q A B X := by
  obtain ⟨L,l,endsL,varsL⟩ := a
  obtain ⟨R,r,endsR,varsR⟩ := b
  let Y : Panel := fun t i => if i ≤ k then L t i else R t (i-k)
  have left (t i : Nat) (le : i ≤ k) : Y t i = L t i := if_pos le
  have right (t i : Nat) (le : k ≤ i) (ht : t ≤ 12) : Y t i = R t (i-k) := by
    rcases Nat.eq_or_lt_of_le le with same|later
    · subst i
      rw [left t k (by omega),Nat.sub_self,l.right t (by omega) ht,r.left t (by omega) ht]
    · exact if_neg (by omega)
  refine ⟨Y,⟨⟨?_,?_⟩,?_,?_⟩,?_,?_⟩
  · intro t i lo hi ix
    by_cases first : i < k
    · rw [left t i (by omega),left t (i+1) first]
      exact l.hor t i lo hi first
    rw [right t i (by omega) hi,right t (i+1) (by omega) hi,show i+1-k=i-k+1 by omega]
    exact r.hor t (i-k) lo hi (by omega)
  · intro t i lo hi ix
    by_cases first : i ≤ k
    · rw [left t i first,left (t+1) i first]
      exact l.ver t i lo hi first
    rw [right t i (by omega) (by omega),right (t+1) i (by omega) hi]
    have e := r.ver t (i-k) lo hi (by omega)
    rwa [show k+(i-k)=i by omega] at e
  · intro t lo hi
    rw [left t 0 (by omega)]
    exact l.left t lo hi
  · intro t lo hi
    rw [right t q (by omega) hi]
    exact r.right t lo hi
  · intro i ix
    by_cases first : i ≤ k
    · rw [left 0 i first,left 12 i first]
      exact endsL i first
    rw [right 0 i (by omega) (by omega),right 12 i (by omega) (by omega)]
    have e := endsR (i-k) (by omega)
    dsimp only at e
    rwa [show k+(i-k)=i by omega] at e
  · intro i ix
    by_cases first : i ≤ k
    · rw [varsL i first]
      simp only [Changes,left _ _ first]
    have e := varsR (i-k) (by omega)
    change Changes X 14 (k+(i-k)) ↔ Changes R 12 (i-k) at e
    rw [show k+(i-k)=i by omega] at e
    rw [e]
    constructor
    · rintro ⟨t,lt,diff⟩
      refine ⟨t,lt,?_⟩
      rw [right t i (by omega) (by omega),right (t+1) i (by omega) lt]
      exact diff
    · rintro ⟨t,lt,diff⟩
      rw [right t i (by omega) (by omega),right (t+1) i (by omega) lt] at diff
      exact ⟨t,lt,diff⟩

theorem shorten (core : Core) (h : Band p q A B 0 14 X) (high : q ≤ 5) :
    Short p q A B X := by
  induction q using Nat.strongRecOn generalizing p A B X with
  | ind q ih =>
    by_cases small : q ≤ 1
    · apply flat h
      intro i ix
      by_cases side : i = 0
      · subst i
        rw [h.left 5 (by decide) (by decide),h.left 6 (by decide) (by decide),
          h.left 7 (by decide) (by decide)]
        exact ⟨rfl,rfl⟩
      · rw [show i = q by omega,h.right 5 (by decide) (by decide),
          h.right 6 (by decide) (by decide),h.right 7 (by decide) (by decide)]
        exact ⟨rfl,rfl⟩
    by_cases strict : A-q < B ∧ B < A+q
    · by_cases interior : ∀ i, 0 < i → i < q → Changes X 14 i
      · exact moving core h (by omega) high strict interior
      obtain ⟨k,pos,lt,fixed⟩ : ∃ k, 0 < k ∧ k < q ∧ ¬ Changes X 14 k := by
        apply Classical.byContradiction
        intro no
        apply interior
        intro i pos lt
        exact Classical.byContradiction (fun noCh => no ⟨i,pos,lt,noCh⟩)
      have a : Band p k A (X 0 k) 0 14 X :=
        ⟨⟨fun t i lo hi ix => h.hor t i lo hi (by omega),
          fun t i lo hi ix => h.ver t i lo hi (by omega)⟩,h.left,
          fun t _ hi => constant_of_no_change fixed t hi⟩
      have b : Band (fun i => p (k+i)) (q-k) (X 0 k) B 0 14 (fun t i => X t (k+i)) := by
        refine ⟨⟨fun t i lo hi ix => h.hor t (k+i) lo hi (by omega),
          fun t i lo hi ix => h.ver t (k+i) lo hi (by omega)⟩,
          fun t _ hi => constant_of_no_change fixed t hi,?_⟩
        intro t lo hi
        rw [show k+(q-k)=q by omega]
        exact h.right t lo hi
      exact join lt (ih k (by omega) a (by omega)) (ih (q-k) (by omega) b (by omega))
    apply flat h
    intro i ix
    have a := h.inside 5 i ix (by omega) (by omega)
    have b := h.inside 6 i ix (by omega) (by omega)
    have c := h.inside 7 i ix (by omega) (by omega)
    unfold low HeightRamp.high at a b c
    omega

/-- Restore all six columns, retaining the exact support of variation. -/
theorem assemble (core : ∀ (p : RampPath.Phase) (q : Nat) (B : Int) (X : RampPath.Panel),
    2 ≤ q → q ≤ 5 → - (q:Int) < B → B < q → RampPath.Band p q 0 B 0 14 X →
    ∃ Y, RampPath.Band p q 0 B 0 12 Y ∧
      (∀ i, i ≤ q → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
      ∀ i, 0 < i → i < q → RampPath.Changes Y 12 i)
    (p : RampPath.Phase) (A B : Int) (X : RampPath.Panel) (h : RampPath.Band p 5 A B 0 14 X) :
    ∃ Y, RampPath.Band p 5 A B 0 12 Y ∧
      (∀ i, i ≤ 5 → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
      ∀ i, i ≤ 5 → (RampPath.Changes X 14 i ↔ RampPath.Changes Y 12 i) :=
  shorten core h (by decide)

end Strip.ShortSplit
