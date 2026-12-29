import Strip.LocalNine

/-!
# The five parts of the sharp charge on an entire board

Two eleven-row ends leave all remaining rows for a fifth part. The two
halves of each end contain the old eight-by-eight squares. Sorting the
ends and then the halves of the cheaper end fixes the reflections used
by a whole-board check. We count both ways so the charge on the five
parts is exactly the row ledger plus the two units from the tree.
-/
namespace Strip.WholeBudget

open Grid Prune Cells Strip.Core CornerCost CornerGrid Incidence TreeCount
open AngleLower VerticalEnds SevenCornerGrid

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable {w : Board} {T P F : Sites} {m : Nat}

private theorem add (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- The physical rows of the middle, with both coordinates zero-based. -/
def middle (m : Nat) : Sites :=
  (List.range' 11 (m-22)).flatMap fun y => (List.finRange 18).map (fun i => (y,i))

theorem mem_middle (x : Cell 18) : x ∈ middle m ↔ 11 ≤ x.1 ∧ x.1 + 11 < m := by
  obtain ⟨y,i⟩ := x
  have yes : ∀ j : Fin 18, j ∈ List.finRange 18 := by decide +kernel
  simp only [middle,List.mem_flatMap,List.mem_range',List.mem_map,Prod.mk.injEq,
    Nat.one_mul,yes,true_and,exists_eq_right]
  constructor
  · rintro ⟨k,lt,e⟩
    omega
  · intro h
    exact ⟨y-11,by omega,by omega⟩

private theorem midDistinct (m : Nat) : (middle m).Nodup := by
  have rows (s : List Nat) (nd : s.Nodup) :
      (s.flatMap fun y => (List.finRange 18).map (fun i => (y,i))).Nodup := by
    induction s with
    | nil => simp
    | cons y s ih =>
      obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_,ih rest,?_⟩
      · have same (l : List (Fin 18)) (unique : l.Nodup) :
            (l.map (fun i => (y,i))).Nodup := by
          induction l with
          | nil => simp
          | cons i l next =>
            obtain ⟨fresh,left⟩ := List.nodup_cons.mp unique
            simp [fresh,next left]
        exact same _ (by decide +kernel)
      · intro a ha b hb eq
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hb
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
        exact no ((Prod.mk.inj eq).1.symm ▸ hr)
  exact rows _ (List.nodup_range' 1)

def pieces (m : Nat) : Sites := SevenCornerGrid.corners m ++ middle m

theorem distinct (big : 23 ≤ m) : (pieces m).Nodup := by
  refine List.nodup_append.mpr ⟨SevenCornerGrid.disjoint big,midDistinct m,?_⟩
  intro x hx z hz e
  subst z
  have range := mem_middle x |>.mp hz
  rcases List.mem_append.mp hx with lo | hi
  · obtain ⟨i,li,hi,r⟩ := CapEndCost.rowOfSide lo
    simp [yAt] at r
    omega
  · obtain ⟨i,li,hi,r⟩ := CapEndCost.rowOfSide hi
    simp [yAt] at r
    omega

private theorem endRow (v : Bool) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) (c : Fin 18) :
    (yAt m v i,c) ∈ SevenCornerGrid.side m v := by
  have half (h : Bool) (j : Nat) (l : 1 ≤ j) (u : j ≤ 9) (e : xAt h j = c) :
      (yAt m v i,c) ∈ SevenCornerGrid.patch m v h := by
    apply List.mem_map.mpr
    refine ⟨(i,j),List.mem_flatMap.mpr ⟨i,?_,List.mem_map.mpr ⟨j,?_,rfl⟩⟩,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp [cell,e]
  apply List.mem_append.mpr
  by_cases left : c.val < 9
  · exact .inl (half false (c.val+1) (by omega) (by omega) (Fin.ext (by simp [xAt]; omega)))
  · exact .inr (half true (18-c.val) (by omega) (by omega) (Fin.ext (by simp [xAt]; omega)))

theorem complete (big : 23 ≤ m) (x : Cell 18) : x ∈ pieces m ↔ x.1 < m := by
  rw [pieces,List.mem_append,mem_middle]
  constructor
  · exact fun h => h.elim (SevenCornerGrid.here big x) (fun _ => by omega)
  obtain ⟨y,i⟩ := x
  simp only [SevenCornerGrid.corners,List.mem_append]
  intro h
  by_cases first : y < 11
  · exact .inl (.inl (by simpa [yAt] using endRow (m:=m) false (y+1) (by omega) (by omega) i))
  by_cases last : m ≤ y + 11
  · have q := endRow (m:=m) true (m-y) (by omega) (by omega) i
    simp only [yAt,↓reduceIte,show m-(m-y) = y by omega] at q
    exact .inl (.inr q)
  exact .inr (by omega)

/-- A pin opposite a right angle at a vertex is determined by the pair
of arms. Thus the product bound in AngleLower is attained. -/
private theorem cornersExact (L : Layout w T P F) {x : Cell 18} (hx : x ∈ T) :
    (oppositePins T P x).length = degV T x * degH T x := by
  refine Nat.le_antisymm ?_ (AngleLower.product L hx)
  obtain ⟨y,i⟩ := x
  let allowed := fun p : Nat × Nat =>
    LocalNine.read T p.1 (i.val+1) && LocalNine.read T (y+1) p.2
  let slots := [(y,i.val),(y,i.val+2),(y+2,i.val),(y+2,i.val+2)].filter allowed
  have nd (s : Sites) (ns : s.Nodup) : (s.map LocalNine.key).Nodup := by
    induction s with
    | nil => simp
    | cons a s ih =>
      obtain ⟨no,rest⟩ := List.nodup_cons.mp ns
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih rest⟩
      intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      exact no (LocalNine.injective e ▸ hb)
  have inj := nd (oppositePins T P (y,i)) (filtered _ _ L.np)
  have bound : ((oppositePins T P (y,i)).map LocalNine.key).length ≤ slots.length := by
    apply Degree.card_le inj
    intro p hp
    obtain ⟨⟨r,j⟩,h,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,vert,hor,a,b⟩ := Angles.mem_bends.mp
      (of_decide_eq_true (List.mem_filter.mp h).2)
    simp only [slots,List.mem_filter,allowed,LocalNine.key,LocalNine.atCell,
      Bool.and_eq_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    dsimp only [Angles.rowArm,Angles.colArm] at vert hor a b
    exact ⟨by omega,a,b⟩
  rw [List.length_map] at bound
  apply Nat.le_trans bound
  rw [← LocalNine.horizontal L.core.nd,← LocalNine.vertical L.core.nd]
  simp only [slots,allowed,List.filter_cons,List.filter_nil]
  cases LocalNine.read T y (i.val+1) <;> cases LocalNine.read T (y+2) (i.val+1) <;>
    cases LocalNine.read T (y+1) i.val <;> cases LocalNine.read T (y+1) (i.val+2) <;> exact Nat.le_refl _

private theorem tree (L : Layout w T P F) :
    (T.map (TurnFee.sharp w T)).sum =
      (T.filter (Corners.rim w)).length + (P.map (fun z => (Angles.bends T z).length)).sum + 2 := by
  have part (s : Sites) (sub : ∀ x ∈ s, x ∈ T) :
      (s.map (degree T)).sum + (s.map (TurnFee.sharp w T)).sum =
        2*s.length + (s.filter (Corners.rim w)).length +
        (s.map (fun x => (oppositePins T P x).length)).sum := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      have rest := ih (fun z h => sub z (List.mem_cons.mpr (.inr h)))
      have hx := sub x (by simp)
      have eq := degreeSurplus L.core.nd x
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        cornersExact L hx]
      rw [TurnFee.sharp,if_pos hx]
      cases e : Corners.rim w x <;> simp <;> omega
  have eq := part T (fun _ h => h)
  rw [doubleCount] at eq
  have edges := TreeCount.twice L.core L.ne
  unfold TreeCount.edges at edges
  omega

private def unused (T F : Sites) := F.filter (fun x => !(decide (x ∈ T)))

private theorem freeCost (L : Layout w T P F) :
    2*(F.length-T.length) ≤ ((unused T F).map (TurnFee.sharp w T)).sum := by
  have ct : (F.filter (fun x => decide (x ∈ T))).length ≤ T.length := by
    apply Degree.card_le (filtered _ _ L.nf)
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have size : (F.filter (fun x => decide (x ∈ T))).length + (unused T F).length = F.length :=
    partition_length _ _
  have two (s : Sites) (sub : ∀ x ∈ s, x ∈ unused T F) :
      (s.map (TurnFee.sharp w T)).sum = 2*s.length := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      obtain ⟨mem,neg⟩ := List.mem_filter.mp (sub x (by simp))
      have no : x ∉ T := by simpa using neg
      have tail := ih (fun y h => sub y (List.mem_cons.mpr (.inr h)))
      rw [List.map_cons,List.sum_cons,tail,TurnFee.sharp,if_neg no,
        if_pos (RowLedger.unsupported L.core ((L.free x).mp mem) no),List.length_cons]
      omega
  rw [two _ (fun _ h => h)]
  omega

/-- The reverse inequality to the usual estimate on a subset requires
a complete board, since omitting even one free site can lose two units. -/
theorem exactCharge (L : Layout w T P F) (big : 23 ≤ w.length) :
    ((pieces w.length).map (TurnFee.sharp w T)).sum = RowLedger.total w T + 2 := by
  refine Nat.le_antisymm
    (TurnFee.sharpBound L _ (distinct big) (fun x => (complete big x).mp)) ?_
  have nd : (T ++ P ++ unused T F).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨L.core.nd,L.np,?_⟩,
      filtered _ _ L.nf,?_⟩
    · intro x t y p e
      subst y
      exact (L.core.sub x t).2 ((L.marks x).mp p)
    · intro x h y f e
      subst y
      obtain ⟨m,no⟩ := List.mem_filter.mp f
      rcases List.mem_append.mp h with t | p
      · simp [t] at no
      · exact ((L.free x).mp m).2 ((L.marks x).mp p)
  have sub (x : Cell 18) (h : x ∈ T ++ P ++ unused T F) : x ∈ pieces w.length := by
    apply (complete big x).mpr
    have existsRow : Here w x := by
      rcases List.mem_append.mp h with left | right
      · rcases List.mem_append.mp left with t | p
        · exact (L.core.sub x t).1
        · obtain ⟨_,a,e,_⟩ := (L.marks x).mp p
          exact ⟨a,e⟩
      · exact ((L.free x).mp (List.mem_filter.mp right).1).1
    exact (List.getElem?_eq_some_iff.mp existsRow.choose_spec).choose
  have pins : P.map (TurnFee.sharp w T) = P.map (Angles.extra T) := by
    apply List.map_congr_left
    intro x hx
    have mark := (L.marks x).mp hx
    have no : x ∉ T := fun ht => (L.core.sub x ht).2 mark
    rw [TurnFee.sharp,if_neg no,if_neg (Nat.ne_of_gt (RowLedger.supported L.core mark))]
  refine Nat.le_trans ?_ (TurnFee.select (TurnFee.sharp w T) _ nd sub (fun _ _ => Nat.le_refl _))
  rw [List.map_append,List.map_append,add,add,pins,tree L,RowLedger.sum_eq L,
    Angles.cost L.core (fun q h => (L.marks q).mp h) F]
  have free := freeCost L
  omega

/-- The first 64 entries when the 11 by 9 corner is sorted by maximum coordinate. -/
def inner (X : Bits) : Nat :=
  (CornerCost.cells.map fun p => LocalNine.window X p.1 p.2).sum

theorem innerFloor (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v u : Bool) :
    6 ≤ inner (mark w.length T v u) := by
  have forbid := RimFork.both L h (by omega) v u
  have low := SixCornerGrid.lower SixCorner.sharp L (by omega) many v u
    (SixCornerGrid.noFork forbid.1) (SixCornerGrid.noFork forbid.2)
  unfold inner
  refine Nat.le_trans low (TurnFee.select _ _ (by decide +kernel) (fun _ e => e) ?_)
  intro p hp
  obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp t
  simp only [axis,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  exact Nat.le_trans (TurnFee.le_sharp L.core.nd w (cell w.length v u i j))
    (Nat.le_of_eq (LocalNine.corner L.core big v u i j (by omega) (by omega) (by omega) (by omega)))

def center (w : Board) (T : Sites) : Nat := ((middle w.length).map (TurnFee.sharp w T)).sum

abbrev half (w : Board) (T : Sites) (v u : Bool) :=
  LocalNine.half (mark w.length T v u)

private theorem splitEnd (L : Layout w T P F) (big : 23 ≤ w.length) (v u : Bool) :
    half w T v u + half w T v (!u) = CapEndCost.cost w T v := by
  rw [LocalNine.cost L.core big]
  cases u
  · rfl
  · exact Nat.add_comm _ _

/-- Reflecting both axes permutes the four corners. It preserves the
middle as a set, so no middle term needs to be recomputed. -/
theorem splitCharge (L : Layout w T P F) (big : 23 ≤ w.length) (v u : Bool) :
    half w T v u + half w T v (!u) + half w T (!v) u + half w T (!v) (!u) + center w T =
      RowLedger.total w T + 2 := by
  have eq := exactCharge L big
  rw [pieces,SevenCornerGrid.corners,List.map_append,List.map_append,add,add] at eq
  change CapEndCost.cost w T false + CapEndCost.cost w T true + center w T =
    RowLedger.total w T + 2 at eq
  rw [Nat.add_assoc (half w T v u + half w T v (!u)),splitEnd L big,splitEnd L big]
  cases v <;> simp only [Bool.not_true,Bool.not_false] <;> omega

/-- The caps are the maximum values needed by the five unary sums. -/
structure Bounds (a b c d e : Nat) : Prop where
  halves : a ≤ b
  ends : a+b ≤ c+d
  first : a+b ≤ 15
  lower : 6 ≤ a ∧ 6 ≤ b ∧ 6 ≤ c ∧ 6 ≤ d
  caps : a ≤ 7 ∧ b ≤ 9 ∧ c ≤ 13 ∧ d ≤ 13 ∧ e ≤ 7
  total : a+b+c+d+e ≤ 31
  excess : (a-6)+(b-6)+(c-6)+(d-6)+e ≤ 7

/-- Any putative excess of eight is forbidden, including vectors with
zero entries, for which the corresponding threshold is omitted. -/
theorem Bounds.reject {a b c d e : Nat} (q : Bounds a b c d e)
    (i j k l r : Nat) (sum : i+j+k+l+r = 8) :
    ¬ ((i = 0 ∨ 6+i ≤ a) ∧ (j = 0 ∨ 6+j ≤ b) ∧
       (k = 0 ∨ 6+k ≤ c) ∧ (l = 0 ∨ 6+l ≤ d) ∧ (r = 0 ∨ r ≤ e)) := by
  have low := q.lower
  have top := q.total
  omega

/-- Normalize by putting the cheaper end first, with its cheaper half
on the left. The other end uses the same horizontal reflection. -/
theorem project (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (pins : 12*w.length ≤ countWord w+9) :
    ∃ v u : Bool, Bounds (half w T v u) (half w T v (!u))
      (half w T (!v) u) (half w T (!v) (!u)) (center w T) ∧
      (∀ r s : Bool, 6 ≤ inner (mark w.length T r s)) := by
  have id := RowLedger.identity L
  have many : 4 < countWord w := by omega
  have orient : ∃ v : Bool, CapEndCost.cost w T v ≤ CapEndCost.cost w T (!v) := by
    rcases Nat.le_total (CapEndCost.cost w T false) (CapEndCost.cost w T true) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨v,sorted⟩ := orient
  obtain ⟨u,_,_,pair,_⟩ := LocalNine.split L h big many v
  refine ⟨v,u,?_,innerFloor L h big many⟩
  have ends : half w T v u + half w T v (!u) ≤ half w T (!v) u + half w T (!v) (!u) := by
    rw [splitEnd L big,splitEnd L big]
    exact sorted
  have eq := splitCharge L big v u
  have low (r s : Bool) : 6 ≤ half w T r s := LocalNine.minimum L h big many r s
  have lower := And.intro (low v u) (And.intro (low v (!u)) (And.intro (low (!v) u) (low (!v) (!u))))
  change half w T v u ≤ half w T v (!u) at pair
  exact ⟨pair,ends,by omega,lower,by omega,by omega,by omega⟩

end Strip.WholeBudget
