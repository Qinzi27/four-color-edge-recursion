import Strip.Angles

/-!
# The exact charge on unshifted rows of the actual critical tree

Frame contacts, multiple support at a prescribed site and unsupported
non-tree sites are charged where they occur. These are the fees before
moving any right-angle contributions or lending between rows.
-/

namespace Strip.RowLedger

open Grid Prune Cells Cost Strip.Core TreeCount Corners Incidence

set_option maxHeartbeats 1000000

variable {n : Nat} {w : List (Pins n)} {T P F : List (Cell n)}

/-- Row numbers are zero-based as in Grid. Columns in the bit table are
one-based so that column zero is a guard to the left of the rectangle. -/
def X (T : List (Cell n)) (y c : Nat) : Nat :=
  (T.filter fun p => decide (p.1 = y ∧ p.2.val + 1 = c)).length

theorem seen (T : List (Cell n)) (y c : Nat) :
    0 < X T y c ↔ ∃ i : Fin n, i.val + 1 = c ∧ (y,i) ∈ T := by
  simp only [X,List.length_pos_iff_exists_mem,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,i⟩,ht,e,f⟩
    change r = y at e
    subst r
    exact ⟨i,f,ht⟩
  · rintro ⟨i,e,h⟩
    exact ⟨(y,i),h,rfl,e⟩

theorem bit (nd : T.Nodup) (y c : Nat) : X T y c ≤ 1 := by
  by_cases pos : 0 < X T y c
  · obtain ⟨i,hi,_⟩ := (seen _ _ _).mp pos
    unfold X
    apply Degree.card_le (t := [(y,i)]) (filtered _ _ nd)
    rintro ⟨r,j⟩ h
    obtain ⟨eq,cj⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    dsimp only at eq cj
    exact List.mem_singleton.mpr (Prod.ext eq (show j = i from Fin.ext (by omega)))
  · omega

theorem present (nd : T.Nodup) (y : Nat) (i : Fin n) :
    X T y (i.val+1) = 1 ↔ (y,i) ∈ T := by
  have b := bit nd y (i.val+1)
  rw [show X T y (i.val+1) = 1 ↔ 0 < X T y (i.val+1) by omega, seen]
  constructor
  · rintro ⟨j,eq,h⟩
    have e : j = i := Fin.ext (by omega)
    exact e ▸ h
  · exact fun h => ⟨i,rfl,h⟩

theorem outside (T : List (Cell n)) (y c : Nat) (h : c = 0 ∨ n < c) :
    X T y c = 0 := by
  by_cases pos : 0 < X T y c
  · obtain ⟨i,e,_⟩ := (seen _ _ _).mp pos
    omega
  · omega

private theorem oneDirection (r y : Nat) (j i : Fin n) :
    (if adjacent (y,i) (r,j) then 1 else 0) =
    (if y = 0 then 0 else if r = y-1 ∧ j.val+1 = i.val+1 then 1 else 0) +
    (if r = y+1 ∧ j.val+1 = i.val+1 then 1 else 0) +
    (if r = y ∧ j.val+1 = i.val then 1 else 0) +
    (if r = y ∧ j.val+1 = i.val+2 then 1 else 0) := by
  simp only [adjacent_iff,Touch,Forward]
  repeat' first | omega | split

private theorem lengthCons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    ((x :: xs).filter p).length = (if p x then 1 else 0) + (xs.filter p).length := by
  cases e : p x <;> simp [e,Nat.add_comm]

theorem four (T : List (Cell n)) (y : Nat) (i : Fin n) :
    degree T (y,i) = (if y = 0 then 0 else X T (y-1) (i.val+1)) +
      X T (y+1) (i.val+1) + X T y i.val + X T y (i.val+2) := by
  induction T with
  | nil => simp [degree,X]
  | cons p T ih =>
    obtain ⟨r,j⟩ := p
    have e := oneDirection r y j i
    simp only [degree,X,lengthCons,decide_eq_true_eq] at ih ⊢
    by_cases h : y = 0 <;> simp [h] at e ih ⊢ <;> omega

def fee (w : List (Pins n)) (T : List (Cell n)) (x : Cell n) : Nat :=
  if x ∈ T then (rim w x).toNat
  else if degree T x = 0 then 2 else degree T x - 1

def row (w : List (Pins n)) (T : List (Cell n)) (y : Nat) : Nat :=
  ((List.finRange n).map (fun i => fee w T (y,i))).sum

def total (w : List (Pins n)) (T : List (Cell n)) : Nat :=
  ((List.range w.length).map (row w T)).sum

private theorem memCol (i : Fin n) : i ∈ List.finRange n := by
  exact List.mem_iff_getElem.mpr ⟨i.val, by simp, Fin.ext (by simp)⟩

private theorem item_le {α : Type} {x : α} {xs : List α} (f : α → Nat)
    (h : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have e := ih h
      omega

theorem fee_le (w : List (Pins n)) (T : List (Cell n)) (y : Nat) (i : Fin n) :
    fee w T (y,i) ≤ row w T y :=
  item_le (fun i => fee w T (y,i)) (memCol i)


private theorem count_one {α : Type} [DecidableEq α] {xs : List α}
    (nd : xs.Nodup) {x : α} (hx : x ∈ xs) : xs.count x = 1 := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases e : a = x
    · subst x
      simp [List.count_eq_zero.mpr fresh]
    · have mem := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      simp [e,ih rest mem]

private theorem reorder {α : Type} [DecidableEq α] {l r : List α}
    (nl : l.Nodup) (nr : r.Nodup) (mem : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases h : x ∈ l
  · rw [count_one nl h, count_one nr ((mem x).mp h)]
  · rw [List.count_eq_zero.mpr h, List.count_eq_zero.mpr (mt (mem x).mpr h)]

private theorem sumPerm {α : Type} {l r : List α} (f : α → Nat)
    (h : l.Perm r) : (l.map f).sum = (r.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem sumAppend {α : Type} (f : α → Nat) (l r : List α) :
    ((l ++ r).map f).sum = (l.map f).sum + (r.map f).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private def grid (n : Nat) (rs : List Nat) : List (Cell n) :=
  rs.flatMap fun y => (List.finRange n).map (fun i => (y,i))

private theorem memGrid {rs : List Nat} {p : Cell n} :
    p ∈ grid n rs ↔ p.1 ∈ rs := by
  obtain ⟨y,i⟩ := p
  simp [grid,memCol]

private theorem nodupGrid {rs : List Nat} (nd : rs.Nodup) : (grid n rs).Nodup := by
  induction rs with
  | nil => simp [grid]
  | cons y ys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    change ((List.finRange n).map (fun i => (y,i)) ++ grid n ys).Nodup
    refine List.nodup_append.mpr ⟨?_,ih rest,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt same
      have eq := congrArg (fun p : Cell n => p.2.val) same
      simp at eq
      omega
    · rintro x hx z hz rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact fresh (memGrid.mp hz)

private theorem gridSum (w : List (Pins n)) (T : List (Cell n)) (rs : List Nat) :
    (rs.map (row w T)).sum = ((grid n rs).map (fee w T)).sum := by
  induction rs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change _ = (((List.finRange n).map (fun i => (y,i)) ++ grid n ys).map (fee w T)).sum
    rw [sumAppend,List.map_map]
    rfl

theorem supported {x : Cell n} (K : Critical w T) (h : Marked w x) :
    0 < degree T x := by
  obtain ⟨q,hq,t⟩ := K.dominates x h
  exact List.length_pos_iff_exists_mem.mpr
    ⟨q,List.mem_filter.mpr ⟨hq,(adjacent_iff _ _).mpr t⟩⟩

theorem unsupported {x : Cell n} (K : Critical w T) (h : Free w x)
    (hx : x ∉ T) : degree T x = 0 := by
  by_cases pos : 0 < degree T x
  · obtain ⟨q,mem⟩ := List.length_pos_iff_exists_mem.mp pos
    obtain ⟨hq,t⟩ := List.mem_filter.mp mem
    exact False.elim (hx (Tight.closed K hq (Core.flip ((adjacent_iff _ _).mp t)) h))
  · omega

private theorem pinSum (L : Layout w T P F) :
    (P.map (fee w T)).sum = duplicate T P := by
  unfold duplicate
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have pin := (L.marks x).mp hx
  have out : x ∉ T := fun h => (L.core.sub x h).2 pin
  rw [fee,if_neg out,if_neg (Nat.ne_of_gt (supported L.core pin))]

private theorem treeSum (w : List (Pins n)) (T : List (Cell n))
    (A : List (Cell n)) (sub : ∀ x ∈ A, x ∈ T) :
    (A.map (fee w T)).sum = (A.filter (rim w)).length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (fun q h => sub q (List.mem_cons.mpr (.inr h)))
    rw [List.map_cons,List.sum_cons,rest,fee,if_pos (sub x (by simp)),lengthCons]
    cases rim w x <;> rfl

private theorem freeSum (L : Layout w T P F) :
    (F.map (fee w T)).sum = (T.filter (rim w)).length + 2*(F.length-T.length) := by
  let p := fun x => decide (x ∈ T)
  let loose := F.filter (fun x => !p x)
  have mem (x : Cell n) : x ∈ F.filter p ↔ x ∈ T := by
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun h => (L.free x).mpr (L.core.sub x h))
  have perm : (F.filter p).Perm T := reorder (filtered _ _ L.nf) L.core.nd mem
  have len : loose.length = F.length-T.length := by
    have split := partition_length p F
    rw [perm.length_eq] at split
    unfold loose
    omega
  have freeFee : (loose.map (fee w T)).sum = 2*loose.length := by
    have same : loose.map (fee w T) = loose.map (fun _ => 2) := by
      apply List.map_congr_left
      intro x h
      obtain ⟨hf,hp⟩ := List.mem_filter.mp h
      have out : x ∉ T := by simpa [p] using hp
      rw [fee,if_neg out,if_pos (unsupported L.core ((L.free x).mp hf) out)]
    rw [same]
    generalize loose = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  rw [← sumPerm _ (List.filter_append_perm p F),sumAppend, sumPerm _ perm,
      treeSum w T T (fun _ h => h)]
  rw [freeFee,len]

/-- This equality counts the full charge, including all multiple contacts. -/
theorem sum_eq (L : Layout w T P F) : total w T = Incidence.cost w T P F := by
  have nd : (P ++ F).Nodup := by
    refine List.nodup_append.mpr ⟨L.np,L.nf,?_⟩
    rintro x p y f rfl
    exact ((L.free x).mp f).2 ((L.marks x).mp p)
  have perm : (grid n (List.range w.length)).Perm (P ++ F) := by
    refine reorder (nodupGrid List.nodup_range) nd ?_
    intro q
    rw [memGrid,List.mem_range,List.mem_append,L.marks,L.free]
    have here : Here w q ↔ q.1 < w.length := by
      unfold Here
      simp only [List.getElem?_eq_some_iff]
      exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩
    rw [← here]
    constructor
    · intro h
      by_cases p : Marked w q
      · exact Or.inl p
      · exact Or.inr ⟨h,p⟩
    · rintro (⟨_,h⟩ | h)
      · exact Cost.here h
      · exact h.1
  rw [total,gridSum,sumPerm _ perm,sumAppend,pinSum L,freeSum L]
  unfold Incidence.cost
  omega

theorem identity (L : Layout w T P F) :
    3 * countWord w + total w T = 2 * (w.length*n) + 2 := by
  rw [sum_eq L]
  exact Incidence.identity L

theorem heavy18 {w : List (Pins 18)} (h : (rect 18 3).minimal w)
    (high : 23 ≤ w.length) (above : 12*w.length < countWord w + 10) :
    ∃ T P F, Layout w T P F ∧ total w T ≤ 29 := by
  obtain ⟨T,P,F,L⟩ := layout h (by omega)
  have bound := identity L
  exact ⟨T,P,F,L,by omega⟩

theorem heavy15 {w : List (Pins 15)} (h : (rect 15 3).minimal w)
    (high : 23 ≤ w.length) (above : 10*w.length < countWord w + 8) :
    ∃ T P F, Layout w T P F ∧ total w T ≤ 23 := by
  obtain ⟨T,P,F,L⟩ := layout h (by omega)
  have bound := identity L
  exact ⟨T,P,F,L,by omega⟩


/-- A clean row has no tree cell on the frame and each other cell has
exactly one contact with the tree. -/
theorem clean {y : Nat} (zero : row w T y = 0) (i : Fin n) :
    ((y,i) ∈ T → ¬ Border w (y,i)) ∧ ((y,i) ∉ T → degree T (y,i) = 1) := by
  have low := fee_le w T y i
  rw [zero,fee] at low
  constructor
  · intro tree side
    rw [if_pos tree, (rim_iff _ _).mpr side] at low
    contradiction
  · intro nt
    rw [if_neg nt] at low
    split at low <;> omega

theorem small {y : Nat} (one : row w T y ≤ 1) (i : Fin n)
    (h : (y,i) ∉ T) : degree T (y,i) = 1 ∨ degree T (y,i) = 2 := by
  have low := Nat.le_trans (fee_le w T y i) one
  rw [fee,if_neg h] at low
  split at low <;> omega

private theorem positiveMember {α : Type} {xs : List α} (f : α → Nat)
    (pos : 0 < (xs.map f).sum) : ∃ a ∈ xs, 0 < f a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons] at pos
    by_cases high : 0 < f x
    · exact ⟨x,List.mem_cons.mpr (.inl rfl),high⟩
    · obtain ⟨a,t,h⟩ := ih (by omega)
      exact ⟨a,List.mem_cons.mpr (.inr t),h⟩

private theorem two_le {α : Type} {xs : List α} {a b : α} (f : α → Nat)
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) : f a + f b ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | restA
    · have h := item_le f ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))
      omega
    rcases List.mem_cons.mp hb with rfl | restB
    · have h := item_le f restA
      omega
    · have h := ih restA restB
      omega

/-- If a row contributes one unit, it has a unique paying site. -/
theorem unit {y : Nat} (one : row w T y = 1) :
    ∃ i : Fin n, fee w T (y,i) = 1 ∧ ∀ j : Fin n, j ≠ i → fee w T (y,j) = 0 := by
  obtain ⟨i,_,pos⟩ := positiveMember (xs := List.finRange n) (fun i => fee w T (y,i))
    (show 0 < row w T y by omega)
  have low := fee_le w T y i
  refine ⟨i,by omega,?_⟩
  intro j ne
  have le : fee w T (y,j) + fee w T (y,i) ≤ row w T y :=
    two_le (fun k => fee w T (y,k)) (memCol j) (memCol i) ne
  omega

/-- The count of prescribed cells bounds the size of the critical tree from below. -/
theorem size (L : Layout w T P F) : countWord w ≤ 4*T.length := by
  have a := directions L.core L.np L.marks
  have b := contacts (P := P) L.core (fun z h => (L.marks z).mp h)
  have c := L.count
  omega

theorem treeNeed (L : Layout w T P F) (many : 4 < countWord w)
    {p : Cell n} (hp : p ∈ T) : 1 ≤ degree T p := by
  have other : ∃ q ∈ T, q ≠ p := by
    apply Classical.byContradiction
    intro all
    have le : T.length ≤ 1 := by
      refine Degree.card_le (t := [p]) L.core.nd ?_
      intro q h
      exact List.mem_singleton.mpr (Classical.byContradiction (fun ne => all ⟨q,h,ne⟩))
    have lt := size L
    omega
  obtain ⟨q,hq,ne⟩ := other
  obtain ⟨x,z,_,hz,e,_,adj⟩ := Connected.crossing L.core (fun r => r = p) hp hq rfl ne
  subst x
  exact List.length_pos_iff_exists_mem.mpr
    ⟨z,List.mem_filter.mpr ⟨hz,(adjacent_iff _ _).mpr adj⟩⟩

private theorem noBend (K : Critical w T) {z x : Cell n} (b : x ∈ Angles.bends T z)
    (zero : row w T z.1 = 0) : False := by
  have pin := Angles.opposite K b
  have many := Angles.pin K pin
  have pos : 0 < (Angles.bends T z).length := List.length_pos_iff_exists_mem.mpr ⟨x,b⟩
  have deg : degree T z = 1 := (clean zero z.2).2 (fun h => (K.sub z h).2 pin)
  omega

/-- A horizontal tree edge in a row forces a right angle in that row
unless the complete tree fits in a single row. -/
theorem angleOfEdge (L : Layout w T P F) (large : 4*n < countWord w)
    {y : Nat} {i j : Fin n} (adj : i.val+1 = j.val)
    (first : (y,i) ∈ T) (second : (y,j) ∈ T) :
    ∃ z x : Cell n, x.1 = y ∧ x ∈ Angles.bends T z := by
  let Q := fun x : Cell n => x.1 = y ∧ ∃ v : Cell n, v ∈ T ∧
    v.1 = x.1 ∧ (x.2.val+1 = v.2.val ∨ v.2.val+1 = x.2.val)
  have inside : Q (y,i) := ⟨rfl,(y,j),second,rfl,.inl adj⟩
  have outsideQ : ∃ q ∈ T, ¬ Q q := by
    apply Classical.byContradiction
    intro all
    have le : T.length ≤ ((List.finRange n).map (fun k => (y,k))).length := by
      apply Degree.card_le L.core.nd
      rintro ⟨r,k⟩ h
      have same : r = y := (show Q (r,k) from
        Classical.byContradiction (fun no => all ⟨_,h,no⟩)).1
      exact List.mem_map.mpr ⟨k,memCol k,by rw [same]⟩
    have a := size L
    simp only [List.length_map,List.length_finRange] at le
    omega
  obtain ⟨q,hq,out⟩ := outsideQ
  obtain ⟨x,v,hx,hv,⟨eq,u,hu,hor,near⟩,no,edge⟩ :=
    Connected.crossing L.core Q first hq inside out
  have split : (v.1 = x.1 ∧ (v.2.val+1 = x.2.val ∨ x.2.val+1 = v.2.val)) ∨
      (v.2 = x.2 ∧ (x.1+1 = v.1 ∨ v.1+1 = x.1)) := by
    rcases edge with (⟨a,b⟩ | ⟨a,b⟩) | (⟨a,b⟩ | ⟨a,b⟩)
    · exact .inr ⟨b.symm,.inl a⟩
    · exact .inl ⟨a.symm,.inr b⟩
    · exact .inr ⟨b,.inr a⟩
    · exact .inl ⟨a,.inl b⟩
  rcases split with ⟨e,h⟩ | ⟨e,h⟩
  · exact False.elim (no ⟨e.trans eq,x,hx,e.symm,h⟩)
  · exact ⟨_,x,eq,Angles.fromArms hx hu hv hor e near h⟩

/-- Every horizontal component between clean rows would be isolated.
The size bound rules out the entire tree lying in a single row. -/
theorem separate (L : Layout w T P F) (large : 4*n < countWord w)
    {y : Nat} (positive : 0 < y) (up : row w T (y-1) = 0) (down : row w T (y+1) = 0)
    {i j : Fin n} (adj : i.val+1 = j.val) (first : (y,i) ∈ T) (second : (y,j) ∈ T) :
    False := by
  obtain ⟨z,x,e,b⟩ := angleOfEdge L large adj first second
  apply noBend L.core b
  rcases (Angles.mem_bends.mp b).2.1 with a | a
  · rwa [show z.1 = y+1 by omega]
  · rwa [show z.1 = y-1 by omega]

end Strip.RowLedger
