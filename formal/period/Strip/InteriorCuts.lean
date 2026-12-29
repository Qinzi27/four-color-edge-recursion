import Strip.TurnFee

/-!
# Interior cuts of an eighteen-column critical region

A list of sixteen or more distinct sites cannot be disjoint from both
the tree and its neighbours. Otherwise the sharp charges on that list
alone are at least 32, while the entire board has budget at most 31.
Apply this test to the four sides, then use connectivity across each
cut. Coordinates are zero-based. A cut numbered i separates i-1 and i.
-/
namespace Strip.InteriorCuts
open Grid Prune TreeCount Incidence TurnFee

variable {w : List (Pins 18)} {T P F : List (Cell 18)}

private theorem twice (s : List (Cell 18)) (f : Cell 18 → Nat)
    (h : ∀ x ∈ s, f x = 2) : (s.map f).sum = 2*s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.map_cons,List.sum_cons,h x (by simp),
      ih (fun y hy => h y (List.mem_cons.mpr (.inr hy))),List.length_cons]
    omega

private theorem hit (L : Layout w T P F) (many : 12*w.length ≤ countWord w + 9)
    (s : List (Cell 18)) (nd : s.Nodup) (here : ∀ x ∈ s, x.1 < w.length)
    (long : 16 ≤ s.length) :
    ∃ t ∈ T, ∃ x ∈ s, x = t ∨ Touch x t := by
  apply Classical.byContradiction
  intro no
  have full (x : Cell 18) (hx : x ∈ s) : sharp w T x = 2 := by
    have outside : x ∉ T := fun h => no ⟨x,h,x,hx,.inl rfl⟩
    have zero : degree T x = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp pos
      obtain ⟨tT,touch⟩ := List.mem_filter.mp ht
      exact no ⟨t,tT,x,hx,.inr ((adjacent_iff x t).mp touch)⟩
    rw [sharp,if_neg outside,if_pos zero]
  have limit := sharpBound L s nd here
  rw [twice _ _ full,RowLedger.sum_eq L] at limit
  have id := Incidence.identity L
  omega

private theorem row (L : Layout w T P F) (many : 12*w.length ≤ countWord w + 9)
    (r : Nat) (hr : r < w.length) :
    ∃ t ∈ T, t.1 ≤ r+1 ∧ r ≤ t.1+1 := by
  let s := (List.finRange 18).map (fun j => (r,j))
  have nd : s.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt same
    have eq := congrArg (fun p : Cell 18 => p.2.val) same
    simp [s] at eq
    omega
  have here (x : Cell 18) (mem : x ∈ s) : x.1 < w.length := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact hr
  obtain ⟨t,ht,x,hx,near⟩ := hit L many s nd here (by simp [s])
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  refine ⟨t,ht,?_⟩
  rcases near with e | ((⟨e,_⟩ | ⟨e,_⟩) | (⟨e,_⟩ | ⟨e,_⟩))
  · subst t; simp
  all_goals simp only at e; omega

private theorem column (L : Layout w T P F) (many : 12*w.length ≤ countWord w + 9)
    (big : 23 ≤ w.length) (j : Fin 18) :
    ∃ t ∈ T, t.2.val ≤ j.val+1 ∧ j.val ≤ t.2.val+1 := by
  let s := (List.range w.length).map (fun r => (r,j))
  have nd : s.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt same
    have eq := congrArg (fun p : Cell 18 => p.1) same
    simp [s] at eq
    omega
  have here (x : Cell 18) (mem : x ∈ s) : x.1 < w.length := by
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mp h
  obtain ⟨t,ht,x,hx,near⟩ := hit L many s nd here (by simp [s]; omega)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  refine ⟨t,ht,?_⟩
  rcases near with e | ((⟨_,e⟩ | ⟨_,e⟩) | (⟨_,e⟩ | ⟨_,e⟩))
  · subst t; simp
  all_goals simp only at e; omega

/-- Every horizontal cut with at least two rows on each side contains
a vertical edge of the critical tree. -/
theorem horizontal (L : Layout w T P F) (many : 12*w.length ≤ countWord w + 9)
    (i : Nat) (lo : 2 ≤ i) (hi : i+2 ≤ w.length) :
    ∃ j : Fin 18, (i-1,j) ∈ T ∧ (i,j) ∈ T := by
  obtain ⟨a,ha,up,_⟩ := row L many 0 (by omega)
  obtain ⟨b,hb,_,down⟩ := row L many (w.length-1) (by omega)
  obtain ⟨⟨r,j⟩,⟨s,k⟩,x,y,l,u,edge⟩ :=
    Connected.crossing L.core (fun p => p.1 < i) ha hb (by omega) (by omega)
  change r < i at l
  change ¬ s < i at u
  unfold Touch Forward at edge
  simp only at edge
  rcases edge with (⟨e,rfl⟩ | ⟨e,_⟩) | (⟨e,_⟩ | ⟨e,_⟩)
  · rw [show r=i-1 by omega] at x
    rw [show s=i by omega] at y
    exact ⟨_,x,y⟩
  all_goals omega

/-- Every vertical cut with at least two columns on each side contains
a horizontal tree edge at an actual row of the board. -/
theorem vertical (L : Layout w T P F) (many : 12*w.length ≤ countWord w + 9)
    (big : 23 ≤ w.length) (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 16) :
    ∃ r, r < w.length ∧ (r,⟨j-1,by omega⟩) ∈ T ∧ (r,⟨j,by omega⟩) ∈ T := by
  obtain ⟨a,ha,left,_⟩ := column L many big 0
  obtain ⟨b,hb,_,right⟩ := column L many big 17
  change a.2.val ≤ 0+1 at left
  change 17 ≤ b.2.val+1 at right
  obtain ⟨⟨r,i⟩,⟨s,k⟩,x,y,l,u,edge⟩ :=
    Connected.crossing L.core (fun p => p.2.val < j) ha hb (by omega) (by omega)
  change i.val < j at l
  change ¬ k.val < j at u
  unfold Touch Forward at edge
  simp only at edge
  rcases edge with (⟨_,e⟩ | ⟨rfl,e⟩) | (⟨_,e⟩ | ⟨_,e⟩)
  · omega
  · obtain ⟨_,onBoard⟩ := (L.core.sub _ x).1
    obtain ⟨hr,_⟩ := List.getElem?_eq_some_iff.mp onBoard
    refine ⟨r,hr,?_⟩
    rw [show (⟨j-1,by omega⟩ : Fin 18)=i by apply Fin.ext; simp only; omega,
      show (⟨j,by omega⟩ : Fin 18)=k by apply Fin.ext; simp only; omega]
    exact ⟨x,y⟩
  all_goals omega

/-- The two cut conditions together. The layout already includes the
criticality data, so no further use of minimality is needed. -/
theorem cuts (_h : (rect 18 3).minimal w) (L : Layout w T P F)
    (big : 23 ≤ w.length) (many : 12*w.length ≤ countWord w + 9) :
    (∀ i : Nat, 2 ≤ i → i+2 ≤ w.length →
      ∃ j : Fin 18, (i-1,j) ∈ T ∧ (i,j) ∈ T) ∧
    (∀ (j : Nat) (_lo : 2 ≤ j) (_hi : j ≤ 16),
      ∃ r, r < w.length ∧ (r,⟨j-1,by omega⟩) ∈ T ∧ (r,⟨j,by omega⟩) ∈ T) :=
  ⟨horizontal L many,vertical L many big⟩

end Strip.InteriorCuts
