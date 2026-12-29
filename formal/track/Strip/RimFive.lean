import Strip.EndTenBudget

/-!
# Five units for the rim and unused free sites

Suppose that four units suffice. Each corner already needs a free rim
cell, so no free cell outside the tree remains. All four corners are
marked, and the four tree cells on the rim are their four unique
supports. The only possible payments on an end row are then one unit
each at columns 2, 3, 16 and 17.

On the other hand, when the total fee is at most 14, the two first
eight-row bills are at least 6 each. Either one is exactly 6, or both
are 7 and the intervening rows are all free of charge. In both cases
the relevant end lemma gives at least 6 units on an end row.
-/
namespace Strip.RimFive

open Grid Prune Cells TreeCount CornerGrid RowLedger Incidence Corners CornerSum

set_option maxHeartbeats 2200000
variable {w : Board} {T P F : Sites}

private theorem first (L : Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) (few : total w T ≤ 14) :
    ∃ y, (y = 0 ∨ y+1 = w.length) ∧ 6 ≤ row w T y := by
  have a := endBound L (by omega) (by omega) false
  have b := endBound L (by omega) (by omega) true
  by_cases top : ends w T false = 6
  · exact ⟨yAt w.length false 1,.inl rfl,CornerEnd.boundary (v := false) L (by omega) many top⟩
  by_cases bot : ends w T true = 6
  · exact ⟨yAt w.length true 1,.inr (by simp [yAt]; omega),CornerEnd.boundary (v := true) L (by omega) many bot⟩
  have split := splitRows w T (by omega)
  have zero : middle w T = 0 := by omega
  change BandBudget.tally (row w T) 8 (w.length-16) = 0 at zero
  rw [show w.length-16 = w.length-18+1+1 by omega,BandBudget.head,BandBudget.head] at zero
  refine ⟨yAt w.length false 1,.inl rfl,EndTenGrid.first L (by omega) many false (by omega) ?_⟩
  change row w T 8 + row w T (8+1) ≤ 1
  omega

/-- Every on-board cell outside the tree must be marked if no free cell is spare. -/
private theorem marked (L : Layout w T P F) (used : F.length ≤ T.length)
    {p : Cell 18} (inside : p.1 < w.length) (out : p ∉ T) : Marked w p := by
  apply Classical.byContradiction
  intro bare
  have here : Here w p := ⟨w[p.1],by simp [inside]⟩
  have nd : (p :: T).Nodup := List.nodup_cons.mpr ⟨out,L.core.nd⟩
  have large : (p :: T).length ≤ F.length := by
    apply Degree.card_le nd
    intro q h
    apply (L.free q).mpr
    rcases List.mem_cons.mp h with rfl | mem
    · exact ⟨here,bare⟩
    · exact L.core.sub q mem
  rw [List.length_cons] at large
  omega

private theorem fromCorner {p q : Cell 18}
    (endY : p.1 = 0 ∨ p.1+1 = w.length) (endX : p.2.val = 0 ∨ p.2.val = 17)
    (h : Touch p q) :
    Border w q ∧ q.1 ≤ p.1+1 ∧ p.1 ≤ q.1+1 ∧ q.2.val ≤ p.2.val+1 ∧ p.2.val ≤ q.2.val+1 := by
  obtain ⟨d,step⟩ := Tight.direction h
  unfold Tight.Step at step
  unfold Border
  omega

private theorem witness (L : Layout w T P F) (big : 20 ≤ w.length)
    (used : F.length ≤ T.length) (y x : Nat)
    (endY : y = 0 ∨ y+1 = w.length) (endX : x = 0 ∨ x = 17) :
    ∃ q ∈ T.filter (rim w), q.1 ≤ y+1 ∧ y ≤ q.1+1 ∧ q.2.val ≤ x+1 ∧ x ≤ q.2.val+1 := by
  let p : Cell 18 := (y,⟨x,by omega⟩)
  have out : p ∉ T := by
    intro h
    exact Tight.noCorner L.core h ⟨endY,by change x=0 ∨ x+1=18; omega⟩
  obtain ⟨q,hq,t⟩ := L.core.dominates p (marked L used (by change y < _; omega) out)
  obtain ⟨side,near⟩ := fromCorner (w := w) endY endX t
  exact ⟨q,List.mem_filter.mpr ⟨hq,(rim_iff _ _).mpr side⟩,near⟩

private structure Shape (w : Board) (T : Sites) : Prop where
  outer (q : Cell 18) (t : q ∈ T) (side : Border w q) :
    q.2.val ≤ 1 ∨ 16 ≤ q.2.val
  separated (p q : Cell 18) (tp : p ∈ T) (tq : q ∈ T) (sp : Border w p) (sq : Border w q)
      (a : p.1 ≤ q.1+2) (b : q.1 ≤ p.1+2)
      (c : p.2.val ≤ q.2.val+2) (d : q.2.val ≤ p.2.val+2) : p = q

private theorem shape (L : Layout w T P F) (big : 20 ≤ w.length)
    (used : F.length ≤ T.length) (few : (T.filter (rim w)).length ≤ 4) : Shape w T := by
  obtain ⟨a,ha,atop,_,aleft,_⟩ := witness L big used 0 0 (.inl rfl) (.inl rfl)
  obtain ⟨b,hb,btop,_,_,bright⟩ := witness L big used 0 17 (.inl rfl) (.inr rfl)
  obtain ⟨c,hc,_,cbot,cleft,_⟩ := witness L big used (w.length-1) 0 (.inr (by omega)) (.inl rfl)
  obtain ⟨d,hd,_,dbot,_,dright⟩ := witness L big used (w.length-1) 17 (.inr (by omega)) (.inr rfl)
  have ab : a ≠ b := by intro eq; subst b; omega
  have ac : a ≠ c := by intro eq; subst c; omega
  have ad : a ≠ d := by intro eq; subst d; omega
  have bc : b ≠ c := by intro eq; subst c; omega
  have bd : b ≠ d := by intro eq; subst d; omega
  have cd : c ≠ d := by intro eq; subst d; omega
  have nd : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
  have all (q : Cell 18) (t : q ∈ T) (s : Border w q) :
      q = a ∨ q = b ∨ q = c ∨ q = d := by
    have hq : q ∈ T.filter (rim w) := List.mem_filter.mpr ⟨t,(rim_iff _ _).mpr s⟩
    by_cases hit : q ∈ [a,b,c,d]
    · simpa using hit
    have many : 5 ≤ (T.filter (rim w)).length := by
      apply Degree.card_le (List.nodup_cons.mpr ⟨hit,nd⟩)
      intro x h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
    omega
  constructor
  · intro q t s
    rcases all q t s with rfl|rfl|rfl|rfl <;> omega
  · intro p q tp tq sp sq i j k l
    have hp := all p tp sp
    have hq := all q tq sq
    rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;>
      first | rfl | omega

private theorem cornerDegree (L : Layout w T P F) (S : Shape w T) {p : Cell 18}
    (endY : p.1 = 0 ∨ p.1+1 = w.length) (endX : p.2.val = 0 ∨ p.2.val = 17)
    (pos : 0 < degree T p) : degree T p ≤ 1 := by
  obtain ⟨q,hq⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨tq,aq⟩ := List.mem_filter.mp hq
  obtain ⟨sq,qa,qb,qc,qd⟩ := fromCorner endY endX ((adjacent_iff _ _).mp aq)
  apply Degree.card_le (t := [q]) (filtered _ _ L.core.nd)
  intro r h
  obtain ⟨tr,ar⟩ := List.mem_filter.mp h
  obtain ⟨sr,ra,rb,rc,rd⟩ := fromCorner endY endX ((adjacent_iff _ _).mp ar)
  exact List.mem_singleton.mpr (S.separated r q tr tq sr sq (by omega) (by omega)
    (by omega) (by omega))

private theorem outOfRange (L : Layout w T P F) (c : Nat) :
    X T w.length c = 0 := by
  by_cases pos : 0 < X T w.length c
  · obtain ⟨_,_,h⟩ := (seen T w.length c).mp pos
    obtain ⟨_,e⟩ := (L.core.sub _ h).1
    simp at e
  · omega

private def cap (i : Fin 18) :=
  if i.val=1 ∨ i.val=2 ∨ i.val=15 ∨ i.val=16 then 1 else 0

private theorem atSite (L : Layout w T P F) (S : Shape w T) (used : F.length ≤ T.length)
    (big : 20 ≤ w.length) (y : Nat) (endY : y = 0 ∨ y+1 = w.length) (i : Fin 18) :
    fee w T (y,i) ≤ cap i := by
  have border (j : Fin 18) : Border w (y,j) := by simp only [Border]; omega
  have edge (j : Fin 18) (t : (y,j) ∈ T) : j.val = 1 ∨ j.val = 16 := by
    have bound : j.val ≤ 1 ∨ 16 ≤ j.val := S.outer _ t (border _)
    have out : ¬ (j.val = 0 ∨ j.val+1 = 18) :=
      fun h => Tight.noCorner L.core t ⟨endY,h⟩
    omega
  rw [fee]
  by_cases t : (y,i) ∈ T
  · rw [if_pos t,(rim_iff _ _).mpr (border _)]
    have e := edge _ t
    simp [cap,show i.val=1 ∨ i.val=2 ∨ i.val=15 ∨ i.val=16 by omega]
  have inside : (y,i).1 < w.length := by change y < _; omega
  have pos := supported L.core (marked L used inside t)
  rw [if_neg t,if_neg (Nat.ne_of_gt pos)]
  by_cases corner : i.val = 0 ∨ i.val = 17
  · have bound := cornerDegree (p := (y,i)) L S endY corner pos
    omega
  have hor (c : Nat) : X T y c = 0 ∨ (X T y c = 1 ∧ (c = 2 ∨ c = 17)) := by
    have bit := RowLedger.bit L.core.nd y c
    by_cases pay : 0 < X T y c
    · obtain ⟨j,eq,tj⟩ := (seen T y c).mp pay
      have e := edge _ tj
      omega
    · omega
  have vert : (if y = 0 then 0 else X T (y-1) (i.val+1)) + X T (y+1) (i.val+1) ≤ 1 := by
    rcases endY with rfl|e
    · rw [if_pos rfl,Nat.zero_add]
      exact RowLedger.bit L.core.nd _ _
    · rw [e,outOfRange L,Nat.add_zero]
      split
      · omega
      · exact RowLedger.bit L.core.nd _ _
  have left := hor i.val
  have right := hor (i.val+2)
  have deg := RowLedger.four T y i
  unfold cap
  split <;> omega

private theorem rowBound (L : Layout w T P F) (S : Shape w T) (used : F.length ≤ T.length)
    (big : 20 ≤ w.length) (y : Nat) (endY : y = 0 ∨ y+1 = w.length) :
    row w T y ≤ 4 := by
  have aux (xs : List (Fin 18)) :
      (xs.map (fun i => fee w T (y,i))).sum ≤ (xs.map cap).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (atSite L S used big y endY i) ih
  have h := aux (List.finRange 18)
  rw [show ((List.finRange 18).map cap).sum = 4 by decide] at h
  exact h

theorem five (L : Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) (few : total w T ≤ 14) :
    5 ≤ (T.filter (rim w)).length + 2*(F.length-T.length) := by
  obtain ⟨y,side,high⟩ := first L big many few
  have four := Corners.four L.core (by decide) (by omega) L.free
  have low := Incidence.boundary L
  unfold Incidence.cost at low
  apply Classical.byContradiction
  intro small
  have used : F.length ≤ T.length := by omega
  have S := shape L big used (by omega)
  have bound := rowBound L S used big y side
  omega

end Strip.RimFive
