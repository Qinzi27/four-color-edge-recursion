import Strip.VerticalEnds

/-!
# Right angles forced by the vertical runs of a critical tree

At a tree cell with vertical degree d and horizontal degree h, all d*h
right angles have opposite corners among the actual pins.  The local
quantity d*h + 2 - d - h is 2-h, 1, h for d equal to 0, 1, 2 respectively.
Summing cancels the degrees by the tree identity, leaving two units.
-/

namespace Strip.AngleLower

open Grid Prune Cells Strip.Core TreeCount Corners Incidence RowLedger VerticalEnds

variable {n : Nat} {w : List (Pins n)} {T P F : List (Cell n)}

def degH (T : List (Cell n)) (x : Cell n) : Nat :=
  X T x.1 x.2.val + X T x.1 (x.2.val+2)

/-- The opposite corners at a fixed vertex of the tree. -/
def oppositePins (T P : List (Cell n)) (x : Cell n) :=
  P.filter fun z => decide (x ∈ Angles.bends T z)

private theorem transpose {α β : Type} (s : List α) (t : List β) (f : α → β → Bool) :
    (s.map (fun x => (t.filter (f x)).length)).sum =
    (t.map (fun z => (s.filter (fun x => f x z)).length)).sum := by
  induction s with
  | nil =>
    induction t with
    | nil => rfl
    | cons z t ih => simp at ih ⊢; exact ih
  | cons x s ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction t with
    | nil => simp
    | cons z t ih =>
      cases e : f x z <;>
        simp only [List.map_cons,List.sum_cons,List.filter_cons,e,Bool.false_eq_true,
          ↓reduceIte,List.length_cons] at ih ⊢ <;> omega

theorem doubleCount (T P : List (Cell n)) :
    (T.map (fun x => (oppositePins T P x).length)).sum =
      (P.map (fun z => (Angles.bends T z).length)).sum := by
  unfold oppositePins
  rw [transpose T P (fun x z => decide (x ∈ Angles.bends T z))]
  have restrict (f : Cell n → Bool) :
      T.filter (fun x => decide (x ∈ T.filter f)) = T.filter f := by
    apply List.filter_congr
    intro x hx
    simp [hx]
  simp only [Angles.bends,restrict]

private theorem twoSlots (s : List Nat) (a b r t : Nat) (ab : a ≠ b)
    (one : r ≤ 1) (two : t ≤ 1) (left : 0 < r → a ∈ s) (right : 0 < t → b ∈ s) :
    r+t ≤ s.length := by
  by_cases ha : 0 < r
  · by_cases hb : 0 < t
    · have h : [a,b].length ≤ s.length := by
        apply Degree.card_le (by simp [ab])
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact left ha
        · exact (List.mem_singleton.mp hx).symm ▸ right hb
      simp only [List.length_cons,List.length_nil] at h
      omega
    · have h := List.length_pos_iff_exists_mem.mpr ⟨a,left ha⟩
      omega
  · by_cases hb : 0 < t
    · have h := List.length_pos_iff_exists_mem.mpr ⟨b,right hb⟩
      omega
    · omega

private theorem oneSide (L : Layout w T P F) {y v : Nat} {i : Fin n}
    (here : (y,i) ∈ T) (other : (v,i) ∈ T) (near : y+1 = v ∨ v+1 = y)
    (test : Nat → Bool) (yes : test v = true) :
    degH T (y,i) ≤ ((oppositePins T P (y,i)).filter (fun z => test z.1)).length := by
  let pins := (oppositePins T P (y,i)).filter (fun z => test z.1)
  let cols := pins.map fun z => z.2.val + 1
  have point (c : Nat) (dist : c = i.val ∨ c = i.val + 2) (pos : 0 < X T y c) : c ∈ cols := by
    obtain ⟨j,eq,hit⟩ := (seen T y c).mp pos
    have turn : (y,i) ∈ Angles.bends T (v,j) :=
      Angles.fromArms here hit other rfl rfl (by dsimp only; omega) near
    have pin : (v,j) ∈ P := (L.marks _).mpr (Angles.opposite L.core turn)
    exact List.mem_map.mpr ⟨(v,j), List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨pin,decide_eq_true turn⟩,yes⟩,eq⟩
  have h := twoSlots cols i.val (i.val+2) _ _ (by omega) (bit L.core.nd y i.val)
    (bit L.core.nd y (i.val+2)) (point _ (.inl rfl)) (point _ (.inr rfl))
  simpa only [cols, List.length_map] using h

private theorem partition {α : Type} (s : List α) (test : α → Bool) :
    (s.filter test).length + (s.filter (fun x => !test x)).length = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => cases e : test x <;> simp [e] <;> omega

/-- A separate opposite corner for each perpendicular pair. The two
vertical directions are counted on disjoint sides of the current row. -/
theorem product (L : Layout w T P F) {x : Cell n} (here : x ∈ T) :
    degV T x * degH T x ≤ (oppositePins T P x).length := by
  obtain ⟨y,i⟩ := x
  let up := fun v : Nat => decide (v < y)
  let pins := oppositePins T P (y,i)
  have first : (if y = 0 then 0 else X T (y-1) (i.val+1)) * degH T (y,i) ≤
      (pins.filter (fun z => up z.1)).length := by
    by_cases start : y = 0
    · simp [start]
    rw [if_neg start]
    by_cases p : X T (y-1) (i.val+1) = 1
    · rw [p,Nat.one_mul]
      exact oneSide L here ((present L.core.nd _ _).mp p) (.inr (by omega))
        up (decide_eq_true (by omega))
    · have b := bit L.core.nd (y-1) (i.val+1)
      rw [show X T (y-1) (i.val+1) = 0 by omega, Nat.zero_mul]
      exact Nat.zero_le _
  have second : X T (y+1) (i.val+1) * degH T (y,i) ≤
      (pins.filter (fun z => !up z.1)).length := by
    by_cases p : X T (y+1) (i.val+1) = 1
    · rw [p,Nat.one_mul]
      exact oneSide L here ((present L.core.nd _ _).mp p) (.inl rfl)
        (fun v => !up v) (by simp [up])
    · have b := bit L.core.nd (y+1) (i.val+1)
      rw [show X T (y+1) (i.val+1) = 0 by omega, Nat.zero_mul]
      exact Nat.zero_le _
  change ((if y = 0 then 0 else X T (y-1) (i.val+1)) + X T (y+1) (i.val+1)) *
    degH T (y,i) ≤ pins.length
  rw [Nat.add_mul, ← partition pins (fun z => up z.1)]
  exact Nat.add_le_add first second

/-- Surplus beyond the single unit counted at each vertical endpoint. -/
def surplus (T : List (Cell n)) (x : Cell n) :=
  if degV T x = 0 then 2 - degH T x else if degV T x = 1 then 0 else degH T x

theorem degreeSurplus (nd : T.Nodup) (x : Cell n) :
    degree T x + (if degV T x = 1 then 1 else 0) + surplus T x =
    2 + degV T x * degH T x := by
  obtain ⟨y,i⟩ := x
  have vert : degV T (y,i) ≤ 2 := by
    have a := bit nd (y-1) (i.val+1)
    have b := bit nd (y+1) (i.val+1)
    dsimp only [degV]
    split <;> omega
  have horiz : degH T (y,i) ≤ 2 :=
    Nat.add_le_add (bit nd y i.val) (bit nd y (i.val+2))
  have deg : degree T (y,i) = degV T (y,i) + degH T (y,i) := by
    rw [RowLedger.four]
    dsimp only [degV,degH]
    omega
  rw [deg]
  have cases : degV T (y,i) = 0 ∨ degV T (y,i) = 1 ∨ degV T (y,i) = 2 := by omega
  rcases cases with h | h | h <;> simp [surplus,h] <;> omega

private theorem collect (L : Layout w T P F) (s : List (Cell n)) (sub : ∀ x ∈ s, x ∈ T) :
    (s.map (degree T)).sum + (s.filter (fun x => decide (degV T x = 1))).length +
      (s.map (surplus T)).sum ≤
      2*s.length + (s.map (fun x => (oppositePins T P x).length)).sum := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have tail := ih (fun a ha => sub a (List.mem_cons.mpr (.inr ha)))
    have pair := product L (sub x (List.mem_cons.mpr (.inl rfl)))
    have deg := degreeSurplus L.core.nd x
    by_cases h : degV T x = 1 <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,h,
        decide_eq_true_eq,↓reduceIte] at deg pair ⊢ <;> omega

/-- The endpoint count includes repetitions of a column when it contains
more than one vertical run. The surplus also counts all horizontal branches
of vertices incident to two vertical edges. -/
theorem countSurplus (L : Layout w T P F) :
    (T.filter (fun x => decide (degV T x = 1))).length + (T.map (surplus T)).sum ≤
      (P.map (fun z => (Angles.bends T z).length)).sum + 2 := by
  have h := collect L T (fun _ h => h)
  rw [doubleCount T P] at h
  have tree := TreeCount.twice L.core L.ne
  unfold TreeCount.edges at tree
  omega

theorem count (L : Layout w T P F) :
    (T.filter (fun x => decide (degV T x = 1))).length ≤
      (P.map (fun z => (Angles.bends T z).length)).sum + 2 :=
  Nat.le_trans (Nat.le_add_right _ _) (countSurplus L)

/-- Each column supporting a vertical edge contributes two endpoint
units. The edge levels may depend on the column. -/
theorem columns (L : Layout w T P F) (cols : List (Fin n)) (nd : cols.Nodup)
    (hit : ∀ i ∈ cols, ∃ y : Nat, (y,i) ∈ T ∧ (y+1,i) ∈ T) :
    2*cols.length + (T.map (surplus T)).sum ≤
      (P.map (fun z => (Angles.bends T z).length)).sum + 2 :=
  Nat.le_trans (Nat.add_le_add (countColumns L.core.nd cols nd hit) (Nat.le_refl _)) (countSurplus L)

section Width18

open ColourRun

variable {w : List (Pins 18)} {T P F : List (Cell 18)} {y m : Nat}

def Tracks (T : List (Cell 18)) : Prop :=
  ∃ r : Nat, ∀ i : Fin 6, (r,(triple 6 i).c) ∈ T ∧ (r+1,(triple 6 i).c) ∈ T

theorem lowerSurplus (L : Layout w T P F) (hit : Tracks T) :
    10 + (T.map (surplus T)).sum ≤ (P.map (fun z => (Angles.bends T z).length)).sum := by
  have a := VerticalEnds.count L.core.nd hit
  have b := countSurplus L
  omega

theorem lower (L : Layout w T P F) (hit : Tracks T) :
    10 ≤ (P.map (fun z => (Angles.bends T z).length)).sum :=
  Nat.le_trans (Nat.le_add_right _ _) (lowerSurplus L hit)

/-- Any two consecutive interior rows of a standard band suffice. -/
theorem tracks (B : Band w T y m) (long : 4 ≤ m) : Tracks T := by
  refine ⟨y+1,fun i => ⟨tree B (triple 6 i) ?_,tree B (triple 6 i) ?_⟩⟩ <;>
    unfold Inner <;> omega

theorem band (L : Layout w T P F) (B : Band w T y 8) :
    10 ≤ (P.map (fun z => (Angles.bends T z).length)).sum :=
  lower L (tracks B (by decide))

/-- This version uses only the zero-fee condition at six rows, and
does not need a palette hypothesis or a colouring of the band. -/
theorem runTracks (L : Layout w T P F) (many : 72 < countWord w)
    (R : StandardRun.Run w T y m) (long : 6 ≤ m) : Tracks T := by
  have here (t : Nat) (lo : y < t) (hi : t+1 < y+m) (G : Group 18) : (t,G.c) ∈ T := by
    have e := StandardRun.run18 L many R long t lo hi (G.c.val+1) (by omega) (by omega)
    rw [if_pos (by have := G.centre; omega)] at e
    exact (present L.core.nd t G.c).mp e
  exact ⟨y+1,fun i => ⟨here (y+1) (by omega) (by omega) (triple 6 i),
    here (y+1+1) (by omega) (by omega) (triple 6 i)⟩⟩

/-- Budget remaining after the ten unavoidable angles. -/
theorem residual (L : Layout w T P F) (hit : Tracks T) (low : cost w T P F ≤ 29) :
    (T.filter (rim w)).length + (P.map (Angles.extra T)).sum +
      2*(F.length - T.length) + (T.map (surplus T)).sum ≤ 19 := by
  rw [Angles.cost L.core (fun q h => (L.marks q).mp h) F] at low
  have a := lowerSurplus L hit
  omega

end Width18

end Strip.AngleLower
