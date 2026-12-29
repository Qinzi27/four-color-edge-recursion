import Strip.RowTiling

/-!
# Locating a row by horizontal endpoints

Each row containing a horizontal edge has both a left and a right
endpoint. Discard such rows and their neighbours, paying for all
three rows with two endpoints. A vertical leaf can support a missing
site on just one side, and a pin with a repeated contact and no angle
also consumes a unit. A total fee of seventeen thus rules out at most
twenty-two rows. On any remaining row the tree is a perfect code on
the path of length eighteen, with a vertical neighbour at each centre.
-/
namespace Strip.SparseRow
open Grid Prune Cells RowLedger CornerGrid TreeCount Angles TightCap

set_option maxHeartbeats 1600000

variable {w : Board} {T P F : Sites} {x : Cell 18}

private def hasLeft (T : Sites) (x : Cell 18) :=
  (T.filter (lr x)).any fun y => decide (y.2.val < x.2.val)

private def tip (T : Sites) (b : Bool) (x : Cell 18) :=
  decide (hor T x = 1 ∧ hasLeft T x = b)

private def leaf (T : Sites) (x : Cell 18) :=
  decide (hor T x = 0 ∧ ver T x = 1)

private def faces (T : Sites) (x : Cell 18) :=
  if (x.1+1,x.2) ∈ T then x.1-1 else x.1+1

private def unused (T : Sites) (z : Cell 18) :=
  decide (0 < extra T z)

private def loose (T : Sites) (z : Cell 18) :=
  !decide (z ∈ T)

/-- Follow a horizontal edge in either direction, stopping at an endpoint.
The distance to the chosen wall decreases strictly at each step. -/
private theorem extreme (L : Incidence.Layout w T P F)
    (hx : x ∈ T) (edge : 0 < hor T x) (b : Bool) :
    x.1 ∈ (T.filter (tip T b)).map Prod.fst := by
  induction index : (if b then 17-x.2.val else x.2.val) using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases step : ∃ y ∈ T.filter (lr x), decide (y.2.val < x.2.val) ≠ b
    · obtain ⟨y,hy,go⟩ := step
      obtain ⟨ty,e⟩ := List.mem_filter.mp hy
      obtain ⟨row,near⟩ := of_decide_eq_true e
      have next : 0 < hor T y := List.length_pos_iff_exists_mem.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true ⟨row.symm,near.symm⟩⟩⟩
      have lt : (if b then 17-y.2.val else y.2.val) < d := by
        cases b <;> simp at go index ⊢ <;> omega
      rw [← row]
      exact ih _ lt ty next rfl
    have dir (y : Cell 18) (hy : y ∈ T.filter (lr x)) :
        decide (y.2.val < x.2.val) = b :=
      Classical.byContradiction (fun h => step ⟨y,hy,h⟩)
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp edge
    have one : hor T x ≤ 1 := by
      apply Degree.card_le (t:=[y]) (Cells.filtered _ _ L.core.nd)
      intro z hz
      have dy := dir y hy
      have dz := dir z hz
      have ey := of_decide_eq_true (List.mem_filter.mp hy).2
      have ez := of_decide_eq_true (List.mem_filter.mp hz).2
      apply List.mem_singleton.mpr
      apply Prod.ext (ez.1.trans ey.1.symm)
      apply Fin.ext
      cases b <;> simp at dy dz <;> omega
    have flag : hasLeft T x = b := by
      cases b
      · apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨z,hz,e⟩ := List.any_eq_true.mp yes
        exact Bool.noConfusion (e.symm.trans (dir z hz))
      · exact List.any_eq_true.mpr ⟨y,hy,dir y hy⟩
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨hx,decide_eq_true ⟨by omega,flag⟩⟩,rfl⟩

/-- An endpoint of a horizontal run and a leaf without a horizontal
neighbour draw on disjoint parts of the same degree allowance. -/
private theorem charge (L : Incidence.Layout w T P F) (S : Sites)
    (sub : ∀ z ∈ S, z ∈ T) :
    (S.map (degree T)).sum + (S.filter (tip T false)).length +
      (S.filter (tip T true)).length + (S.filter (leaf T)).length ≤
      2*S.length + (S.map (turn T P)).sum := by
  induction S with
  | nil => simp
  | cons z S ih =>
    have rest := ih (fun q h => sub q (List.mem_cons.mpr (.inr h)))
    have site := sub z (by simp)
    have h := horizontal L z
    have a := add T z
    have c := coverVer L site
    have e := localBound L site
    have v : ver T z ≤ 2 := by
      apply Degree.card_le (t:=[(z.1-1,z.2),(z.1+1,z.2)]) (Cells.filtered _ _ L.core.nd)
      intro y hy
      have k := of_decide_eq_true (List.mem_filter.mp hy).2
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact k.2.elim (fun _ => .inl (Prod.ext (by omega) k.1))
        (fun d => .inr (Prod.ext d.symm k.1))
    have single : degree T z + (tip T false z).toNat +
        (tip T true z).toNat + (leaf T z).toNat ≤ 2 + turn T P z := by
      cases b : hasLeft T z <;> by_cases k : hor T z = 1 <;>
        by_cases p : hor T z = 0 ∧ ver T z = 1 <;> simp [tip,leaf,b,k,p,endpt] at * <;> omega
    have len (p : Cell 18 → Bool) :
        ((z::S).filter p).length = (S.filter p).length + (p z).toNat := by
      cases eq : p z <;> simp [List.filter,eq]
    simp only [len,List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem residual (L : Incidence.Layout w T P F) :
    (T.map (turn T P)).sum + (P.filter (unused T)).length ≤ Incidence.duplicate T P := by
  rw [swapSum T P T]
  have each (z : Cell 18) (hz : z ∈ P) :
      (T.filter (fun x => decide (x ∈ bends T z))).length + (unused T z).toNat ≤
        degree T z - 1 := by
    have a := Angles.pin L.core ((L.marks _).mp hz)
    have b : (T.filter (fun x => decide (x ∈ bends T z))).length ≤ (bends T z).length :=
      Degree.card_le (Cells.filtered _ _ L.core.nd)
        (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    by_cases e : 0 < extra T z <;> simp only [unused, e, decide_true, decide_false,
      Bool.toNat_true, Bool.toNat_false] <;> unfold extra at e <;> omega
  clear L
  unfold Incidence.duplicate
  induction P with
  | nil => simp
  | cons z P ih =>
    have f := each z (by simp)
    have r := ih fun x h => each x (List.mem_cons.mpr (.inr h))
    cases e : unused T z <;> simp [List.filter,e] at f ⊢ <;> omega

/-- Count only the smaller of the two sets of directed endpoints.
It still meets every row in which a horizontal edge occurs. -/
private theorem budget (L : Incidence.Layout w T P F) (high : 4 ≤ w.length) :
    ∃ b : Bool, 2 * (T.filter (tip T b)).length + (T.filter (leaf T)).length +
      (P.filter (unused T)).length + (F.filter (loose T)).length + 2 ≤ total w T := by
  have f := Corners.four L.core (by decide) high L.free
  have bd := Incidence.boundary L
  have sum := RowLedger.sum_eq L
  have tr := TreeCount.twice L.core L.ne
  unfold edges at tr
  have chi := charge L T (fun _ h => h)
  have ext := residual L
  have cover : T.length ≤ (F.filter (fun z => decide (z ∈ T))).length := by
    apply Degree.card_le L.core.nd
    intro z h
    exact List.mem_filter.mpr ⟨(L.free z).mpr (L.core.sub z h),decide_eq_true h⟩
  have split := Cells.partition_length (fun z => decide (z ∈ T)) F
  unfold loose
  by_cases s : (T.filter (tip T false)).length ≤ (T.filter (tip T true)).length
  · exact ⟨false,by omega⟩
  · exact ⟨true,by omega⟩

private structure Clear (T P : Sites) (t : Nat) : Prop where
  strip : ∀ x ∈ T, x.1 ≤ t+1 → t ≤ x.1+1 → hor T x = 0
  tips : ∀ x ∈ T.filter (leaf T), faces T x ≠ t
  pins : ∀ z : Cell 18, z.1=t → z ∉ T → z ∈ P ∧ extra T z = 0

private theorem choose (L : Incidence.Layout w T P F) (high : 4 ≤ w.length)
    (room : 3 * total w T < 2 * w.length + 6) :
    ∃ t : Nat, t < w.length ∧ Clear T P t := by
  obtain ⟨b,h⟩ := budget L high
  let rows := (T.filter (tip T b)).map Prod.fst
  let bad := rows ++ rows.map (· - 1) ++ rows.map (· + 1) ++
    (T.filter (leaf T)).map (faces T) ++ (P.filter (unused T)).map Prod.fst ++
    (F.filter (loose T)).map Prod.fst
  have small : bad.length < w.length := by
    simp only [bad,rows,List.length_append,List.length_map]
    omega
  have some : ∃ t ∈ List.range w.length, t ∉ bad := by
    apply Classical.byContradiction
    intro no
    have le := Degree.card_le (t:=bad) (List.nodup_range (n:=w.length))
      (fun t ht => Classical.byContradiction (fun out => no ⟨t,ht,out⟩))
    rw [List.length_range] at le
    omega
  obtain ⟨t,ht,fresh⟩ := some
  have lt := List.mem_range.mp ht
  simp only [bad,List.mem_append,not_or] at fresh
  obtain ⟨⟨⟨⟨⟨off,down⟩,up⟩,noLeaf⟩,paid⟩,free⟩ := fresh
  refine ⟨t,lt,?_,?_,?_⟩
  · intro x hx a c
    by_cases pos : 0 < hor T x
    · have mark : x.1 ∈ rows := extreme L hx pos b
      exfalso
      rcases (show x.1 = t ∨ x.1-1 = t ∨ x.1+1 = t by omega) with e|e|e
      · exact off (e ▸ mark)
      · exact down (List.mem_map.mpr ⟨_,mark,e⟩)
      · exact up (List.mem_map.mpr ⟨_,mark,e⟩)
    · omega
  · exact fun x hx eq => noLeaf (List.mem_map.mpr ⟨x,hx,eq⟩)
  · intro z eq out
    have pin : z ∈ P := by
      apply (L.marks z).mpr
      apply Classical.byContradiction
      intro no
      have u : z ∈ F := (L.free z).mpr
        ⟨⟨_,List.getElem?_eq_getElem (show z.1 < w.length by omega)⟩,no⟩
      exact free (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨u,by simp [loose,out]⟩,eq⟩)
    refine ⟨pin,?_⟩
    by_cases pos : 0 < extra T z
    · exact False.elim (paid (List.mem_map.mpr
        ⟨z,List.mem_filter.mpr ⟨pin,decide_eq_true pos⟩,eq⟩))
    · omega

/-- A vertical contact at a missing site would be a leaf facing
the chosen row. Its only possible other contact is on the far side. -/
private theorem noVertical (L : Incidence.Layout w T P F) (many : 4 < countWord w)
    {t : Nat} (c : Clear T P t) {z : Cell 18} (eq : z.1 = t) (out : z ∉ T) :
    ver T z = 0 := by
  by_cases pos : 0 < ver T z
  · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
    obtain ⟨tx,rel⟩ := List.mem_filter.mp hx
    obtain ⟨col,near⟩ := of_decide_eq_true rel
    have none := c.strip x tx (by omega) (by omega)
    have adj := treeNeed L many tx
    have sum := add T x
    have far (y : Cell 18) (hy : y ∈ T.filter (updn x)) :
        y.2 = x.2 ∧ (y.1+1=x.1 ∨ x.1+1=y.1) ∧ y.1 ≠ z.1 := by
      obtain ⟨ty,m⟩ := List.mem_filter.mp hy
      obtain ⟨same,step⟩ := of_decide_eq_true m
      have ne : y.1 ≠ z.1 := by
        intro e
        have sameZ : y = z := Prod.ext e (same.trans col)
        exact out (sameZ ▸ ty)
      exact ⟨same,step,ne⟩
    have nonzero : 0 < ver T x := by omega
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp nonzero
    have yy := far y hy
    have one : ver T x ≤ 1 := by
      apply Degree.card_le (t:=[y]) (Cells.filtered _ _ L.core.nd)
      intro u hu
      have uu := far u hu
      exact List.mem_singleton.mpr (Prod.ext (by omega) (uu.1.trans yy.1.symm))
    exfalso
    apply c.tips x (List.mem_filter.mpr ⟨tx,decide_eq_true ⟨none,by omega⟩⟩)
    unfold faces
    split
    next mem =>
      have ne : x.1+1 ≠ z.1 := by
        intro same
        have e : (x.1+1,x.2) = z := Prod.ext same col
        exact out (e ▸ mem)
      omega
    next miss =>
      have ne : x.1+1 ≠ y.1 := by
        intro same
        have e : y = (x.1+1,x.2) := Prod.ext same.symm yy.1
        exact miss (e ▸ (List.mem_filter.mp hy).1)
      omega
  · omega

private theorem single (L : Incidence.Layout w T P F) (many : 4 < countWord w)
    {t : Nat} (c : Clear T P t) (i : Fin 18) :
    hor T (t,i) = if (t,i) ∈ T then 0 else 1 := by
  split
  next h => exact c.strip _ h (by simp) (by simp)
  next out =>
    have empty : bends T (t,i) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨tx,vert,horiz,_,arm⟩ := mem_bends.mp hx
      simp only at vert horiz
      have pos : 0 < hor T x := List.length_pos_iff_exists_mem.mpr
        ⟨_,List.mem_filter.mpr ⟨arm,decide_eq_true ⟨rfl,horiz.symm⟩⟩⟩
      have no := c.strip x tx (by omega) (by omega)
      omega
    obtain ⟨hz,e⟩ := c.pins _ rfl out
    have lower := supported L.core ((L.marks _).mp hz)
    have v := noVertical L many c rfl out
    have d := add T (t,i)
    rw [extra,empty,List.length_nil] at e
    omega

/-- At any height with enough rows left after the horizontal charges,
all six standard columns contain a vertical edge. -/
theorem standard (L : Incidence.Layout w T P F) (high : 4 ≤ w.length)
    (many : 4 < countWord w) (room : 3 * total w T < 2 * w.length + 6) :
    ∀ i : Fin 18, i.val%3=1 → ∃ t : Nat, (t,i) ∈ T ∧ (t+1,i) ∈ T := by
  obtain ⟨t,_,c⟩ := choose L high room
  intro i h
  have p := RowTiling.tiles L.core.nd (single L many c) i h
  have need := treeNeed L many p
  have sum := add T (t,i)
  have none := c.strip _ p (by simp) (by simp)
  have pos : 0 < ver T (t,i) := by omega
  obtain ⟨⟨s,j⟩,hy⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨q,e⟩ := List.mem_filter.mp hy
  simp only [updn,decide_eq_true_eq] at e
  rcases e with ⟨rfl,rfl|rfl⟩
  · exact ⟨s,q,p⟩
  · exact ⟨t,p,q⟩

theorem run (L : Incidence.Layout w T P F) (high : 23 ≤ w.length)
    (many : 72 < countWord w) (cheap : total w T ≤ 17) :
    ∀ i : Fin 18, i.val%3=1 → ∃ t : Nat, (t,i) ∈ T ∧ (t+1,i) ∈ T :=
  standard L (by omega) (by omega) (by omega)

end Strip.SparseRow
