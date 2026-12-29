import Strip.CornerGrid
import Strip.Connected

/-!
# What the expensive end must contain

The eleven rows of one end contain every horizontal tree edge.  Each
occupied centre at the opposite rim must travel vertically through the
cut between inward rows twelve and eleven.  A second family of cuts,
one for each gap between columns two and seventeen, forces a horizontal
crossing in the expensive end.  All cuts are in the actual critical
region.  No connectivity of an artificially truncated region is assumed.

The coordinates of the local masks are one-based.  The ambient columns
are elements of Fin 18 and thus zero-based.
-/
namespace Strip.HeavyCut

open CornerGrid Grid Prune Cells Incidence

variable {w : Board} {T P F : Sites} {v : Bool}

/-- A cut certificate in ambient grid coordinates. -/
structure Shape (w : Board) (T : Sites) (v : Bool) : Prop where
  entry : ∀ c : Fin 18, c.val % 3 = 1 → (yAt w.length v 11,c) ∈ T
  guardRow : ∀ c : Fin 18, (yAt w.length v 12,c) ∈ T ↔ c.val % 3 = 1
  cut : ∀ a b : Fin 18, 1 ≤ a.val → a.val ≤ 15 → a.val+1 = b.val →
    ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ (yAt w.length v i,a) ∈ T ∧ (yAt w.length v i,b) ∈ T

/-- An inward row of the board, strictly beyond the eleven-row cap. -/
private def far (m : Nat) (v : Bool) (r : Nat) : Prop :=
  if v then r < m-11 else 11 ≤ r

private theorem crossingRows {m x y : Nat} (big : 23 ≤ m) (a : far m v x)
    (b : ¬ far m v y) (step : x+1 = y ∨ y+1 = x) :
    x = yAt m v 12 ∧ y = yAt m v 11 := by
  cases v <;> simp [far,yAt] at a b ⊢ <;> omega

private theorem centreAtCut (L : Layout w T P F) (big : 23 ≤ w.length)
    (cheap : ∀ c : Fin 18, c.val % 3 = 1 → (yAt w.length (!v) 1,c) ∈ T)
    (no : ∀ y (a b : Fin 18), far w.length v y → (y,a) ∈ T → (y,b) ∈ T →
      (a.val+1 = b.val ∨ b.val+1 = a.val) → False)
    (c : Fin 18) (centre : c.val % 3 = 1) :
    (yAt w.length v 11,c) ∈ T ∧ (yAt w.length v 12,c) ∈ T := by
  obtain ⟨d,hd,ne⟩ : ∃ d : Fin 18, d.val % 3 = 1 ∧ d ≠ c := by
    by_cases one : c = 1
    · exact ⟨16,by decide,by rw [one]; decide⟩
    · exact ⟨1,by decide,Ne.symm one⟩
  let Q := fun p : Cell 18 => p.2 = c ∧ far w.length v p.1
  have inside : Q (yAt w.length (!v) 1,c) := by
    refine ⟨rfl,?_⟩
    cases v <;> simp [yAt,far] <;> omega
  have outside : ¬ Q (yAt w.length (!v) 1,d) := fun q => ne q.1
  obtain ⟨⟨x,a⟩,⟨y,b⟩,hx,hy,⟨ac,xf⟩,yn,adj⟩ :=
    Connected.crossing L.core Q (cheap c centre) (cheap d hd) inside outside
  change a = c at ac
  subst a
  change far w.length v x at xf
  have vert : (x+1 = y ∨ y+1 = x) ∧ b = c := by
    simp only [Touch,Forward] at adj
    rcases adj with (⟨step,eq⟩|⟨rfl,j⟩)|(⟨step,eq⟩|⟨rfl,j⟩)
    · exact ⟨.inl step,eq.symm⟩
    · exact False.elim (no _ _ _ xf hx hy (.inl j))
    · exact ⟨.inr step,eq⟩
    · exact False.elim (no _ _ _ xf hx hy (.inr j))
  obtain ⟨adjY,rfl⟩ := vert
  have yf : ¬ far w.length v y := fun h => yn ⟨rfl,h⟩
  obtain ⟨rfl,rfl⟩ := crossingRows big xf yf adjY
  exact ⟨hy,hx⟩

private theorem neighbour (c : Fin 18) (nc : c.val % 3 ≠ 1) :
    ∃ d : Fin 18, d.val % 3 = 1 ∧ (c.val+1 = d.val ∨ d.val+1 = c.val) := by
  by_cases lo : c.val % 3 = 0
  · exact ⟨⟨c.val+1,by omega⟩,by dsimp only; omega,.inl rfl⟩
  · exact ⟨⟨c.val-1,by omega⟩,by dsimp only; omega,.inr (by dsimp only; omega)⟩

/-- A one-column cut with witnesses near opposite sides of the board. -/
private theorem between (L : Layout w T P F)
    (cheap : ∀ c : Fin 18, c.val % 3 = 1 → (yAt w.length (!v) 1,c) ∈ T)
    (a b : Fin 18) (lo : 1 ≤ a.val) (hi : a.val ≤ 15) (step : a.val+1 = b.val) :
    ∃ y, (y,a) ∈ T ∧ (y,b) ∈ T := by
  obtain ⟨⟨r,i⟩,⟨s,j⟩,hr,hs,left,right,adj⟩ := Connected.crossing L.core
    (fun p => p.2.val ≤ a.val) (cheap 1 (by decide)) (cheap 16 (by decide))
    lo (by change ¬ 16 ≤ a.val; omega)
  simp only [Touch,Forward] at adj
  dsimp only at left right
  have e : r = s := by omega
  have f : i = a := by omega
  have g : j = b := by omega
  subst s i j
  exact ⟨r,hr,hs⟩

theorem force (L : Layout w T P F) (big : 23 ≤ w.length) (v : Bool)
    (cheap : ∀ c : Fin 18, c.val % 3 = 1 → (yAt w.length (!v) 1,c) ∈ T)
    (edges : ∀ y (a b : Fin 18), a.val+1 = b.val → (y,a) ∈ T → (y,b) ∈ T →
      ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ y = yAt w.length v i) : Shape w T v := by
  have no (y : Nat) (a b : Fin 18) (away : far w.length v y)
      (ha : (y,a) ∈ T) (hb : (y,b) ∈ T) (step : a.val+1 = b.val ∨ b.val+1 = a.val) :
      False := by
    obtain ⟨i,lo,hi,rfl⟩ := step.elim (fun e => edges y a b e ha hb) (fun e => edges y b a e hb ha)
    cases v <;> simp [far,yAt] at away <;> omega
  have cross := centreAtCut L big cheap no
  refine ⟨fun c hc => (cross c hc).1,?_,?_⟩
  · intro c
    refine ⟨?_,fun hc => (cross c hc).2⟩
    intro mem
    by_cases hc : c.val % 3 = 1
    · exact hc
    obtain ⟨d,hd,step⟩ := neighbour c hc
    have away : far w.length v (yAt w.length v 12) := by cases v <;> simp [far,yAt] <;> omega
    exact False.elim (no _ c d away mem (cross d hd).2 step)
  · intro a b lo hi step
    obtain ⟨y,ha,hb⟩ := between L cheap a b lo hi step
    obtain ⟨i,il,ih,rfl⟩ := edges y a b step ha hb
    exact ⟨i,il,ih,ha,hb⟩


/-- The conditions on one open half with one extra column across the seam. -/
structure Half (x : CornerCost.Bits) : Prop where
  entry : ∀ j, 1 ≤ j → j ≤ 10 → j % 3 = 2 → x 11 j = true
  guardRow : ∀ j, 1 ≤ j → j ≤ 10 → x 12 j = decide (j % 3 = 2)
  cut : ∀ j, 2 ≤ j → j ≤ 9 →
    ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ x i j = true ∧ x i (j+1) = true

private theorem centres {j : Nat} (h : Bool) (lo : 1 ≤ j) (hi : j ≤ 10) :
    (xAt h j).val % 3 = 1 ↔ j % 3 = 2 := by
  cases h <;> simp [xAt] <;> omega

private theorem read {m i j : Nat} {h : Bool} (ip : 0 < i) (jp : 0 < j) :
    mark m T v h i j = true ↔ (yAt m v i,xAt h j) ∈ T := by
  simp [mark,cell,ip,jp]

/-- In the reflected half the ordering of each crossed pair is reversed.
The index j = 9 covers the same seam edge from either side. -/
theorem Shape.half (s : Shape w T v) (h : Bool) : Half (mark w.length T v h) := by
  constructor
  · intro j lo hi c
    exact (read (by decide) lo).mpr (s.entry _ ((centres h lo hi).mpr c))
  · intro j lo hi
    rw [Bool.eq_iff_iff,read (by decide) lo,s.guardRow,centres h lo hi,decide_eq_true_eq]
  · intro j lo hi
    cases h
    · obtain ⟨i,il,ih,a,b⟩ := s.cut (xAt false j) (xAt false (j+1))
        (by simp [xAt]; omega) (by simp [xAt]; omega) (by simp [xAt]; omega)
      exact ⟨i,il,ih,(read il (by omega)).mpr a,(read il (by omega)).mpr b⟩
    · obtain ⟨i,il,ih,b,a⟩ := s.cut (xAt true (j+1)) (xAt true j)
        (by simp [xAt]; omega) (by simp [xAt]; omega) (by simp [xAt]; omega)
      exact ⟨i,il,ih,(read il (by omega)).mpr a,(read il (by omega)).mpr b⟩

/-- The low bit denotes the first column. Mask 146 selects the three
centres. Mask 510 selects gaps 2 through 9, including the seam. -/
theorem Half.masks {x : CornerCost.Bits} (h : Half x) (k : Fin 10) :
    ((146 : Nat).testBit k.val = true → x 11 (k.val+1) = true) ∧
    x 12 (k.val+1) = (146 : Nat).testBit k.val ∧
    ((510 : Nat).testBit k.val = true →
      ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ x i (k.val+1) = true ∧ x i (k.val+2) = true) := by
  have selected : ∀ t : Fin 10,
      (146 : Nat).testBit t.val = decide ((t.val+1) % 3 = 2) ∧
      (510 : Nat).testBit t.val = decide (1 ≤ t.val ∧ t.val ≤ 8) := by decide +kernel
  rw [(selected k).1,(selected k).2,decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨h.entry _ (by omega) (by omega),h.guardRow _ (by omega) (by omega),?_⟩
  intro bounds
  exact h.cut (k.val+1) (by omega) (by omega)

end Strip.HeavyCut
