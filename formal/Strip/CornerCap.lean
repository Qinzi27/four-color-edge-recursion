import Strip.SparseRow

/-!
# A second unit in every corner

Only endpoints in the six standard columns are reserved for the
vertical-run argument. The rest of the degree inequality is available
at the corners. A corner with a single free boundary cell either
leaves that cell outside the tree or forces a strict degree inequality
inside the same quadrant. Thus the four quadrants contribute eight
units over the twelve central endpoints. The tree degree sum refunds
two units, giving a minimum fee of eighteen.
-/

namespace Strip.CornerCap
open Grid Prune Cells RowLedger CornerGrid TreeCount Angles TightCap
set_option maxHeartbeats 2400000

variable {w : Board} {T P F : Sites} {x : Cell 18}

private def reserve (T : Sites) (z : Cell 18) : Bool :=
  endpt T z && decide (z.2.val%3 = 1)

private def spare (T P : Sites) (z : Cell 18) : Bool :=
  decide (degree T z + (reserve T z).toNat < 2 + turn T P z)

private theorem sumBound (L : Incidence.Layout w T P F) (S : Sites)
    (sub : ∀ z ∈ S, z ∈ T) :
    (S.map (degree T)).sum + (S.filter (reserve T)).length + (S.filter (spare T P)).length ≤
      2*S.length + (S.map (turn T P)).sum := by
  induction S with
  | nil => simp
  | cons z S ih =>
    have tail := ih (fun x h => sub x (List.mem_cons.mpr (.inr h)))
    have e := localBound L (sub z (by simp))
    have cmp : (reserve T z).toNat ≤ (endpt T z).toNat := by
      cases h : endpt T z <;> cases k : decide (z.2.val%3=1) <;> simp only [reserve,h,k] <;> decide
    have unit : degree T z + (reserve T z).toNat + (spare T P z).toNat ≤ 2 + turn T P z := by
      by_cases lt : degree T z + (reserve T z).toNat < 2 + turn T P z <;>
        simp only [spare,lt,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega
    have len (f : Cell 18 → Bool) : ((z::S).filter f).length =
        (f z).toNat + (S.filter f).length := by
      cases h : f z <;> simp [List.filter,h,Nat.add_comm]
    simp only [len,List.map_cons,List.sum_cons,List.length_cons]
    omega

private def remaining (w : Board) (T P F : Sites) :=
  F.filter (Corners.rim w) ++ F.filter (fun x => !decide (x ∈ T)) ++ T.filter (spare T P)

private theorem budget (L : Incidence.Layout w T P F) :
    (T.filter (reserve T)).length + (remaining w T P F).length ≤ total w T + 2 := by
  have b := Incidence.boundary L
  have c := RowLedger.sum_eq L
  have d := turns L
  have e := TreeCount.twice L.core L.ne
  unfold edges at e
  have f := sumBound L T (fun _ z => z)
  have inside : T.length ≤ (F.filter (fun z => decide (z ∈ T))).length := by
    apply Degree.card_le L.core.nd
    intro x hx
    exact List.mem_filter.mpr ⟨(L.free _).mpr (L.core.sub _ hx),decide_eq_true hx⟩
  have partition := Cells.partition_length (fun z => decide (z ∈ T)) F
  simp only [remaining,List.length_append]
  omega


/-- A vertex in the second row next to a missing northern neighbour
has vertical degree at most one. If it is outside a standard column
and cannot extend to both sides, at least one unit remains. -/
private theorem thin (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (v h : Bool) (j : Nat) (index : j=1 ∨ j=4)
    (mem : cell w.length v h 2 j ∈ T)
    (openTop : cell w.length v h 1 j ∉ T)
    (openSide : j = 4 → cell w.length v h 2 3 ∉ T) :
    spare T P (cell w.length v h 2 j) = true := by
  let z := cell w.length v h 2 j
  have off : z.2.val%3 ≠ 1 := by
    change (xAt h j).val%3 ≠ 1
    rcases index with rfl|rfl <;> cases h <;> decide
  have v1 : ver T z ≤ 1 := by
    apply Degree.card_le (t:=[cell w.length v h 3 j]) (Cells.filtered _ _ L.core.nd)
    intro y hy
    obtain ⟨eq,near⟩ := of_decide_eq_true (List.mem_filter.mp hy).2
    have ne : y.1 ≠ yAt w.length v 1 := by
      intro e
      have same : y = cell w.length v h 1 j := Prod.ext e eq
      exact openTop (same ▸ (List.mem_filter.mp hy).1)
    apply List.mem_singleton.mpr
    refine Prod.ext ?_ eq
    cases v <;> simp only [z,cell,yAt,Bool.false_eq_true,if_false,if_true] at near ne ⊢ <;> omega
  have h1 : hor T z ≤ 1 := by
    apply Degree.card_le (t:=[cell w.length v h 2 (j+1)]) (Cells.filtered _ _ L.core.nd)
    intro y hy
    obtain ⟨eq,near⟩ := of_decide_eq_true (List.mem_filter.mp hy).2
    have ne : j = 4 → y.2.val ≠ (xAt h 3).val := by
      intro j4 e
      apply openSide j4
      have same : y = cell w.length v h 2 3 := Prod.ext eq (Fin.ext e)
      exact same ▸ (List.mem_filter.mp hy).1
    apply List.mem_singleton.mpr
    refine Prod.ext eq ?_
    apply Fin.ext
    cases h <;> simp only [z,cell,xAt,Bool.false_eq_true,if_false,if_true] at near ne ⊢ <;> omega
  change spare T P z = true
  have a := TightCap.add T z
  have b := covered L (x:=z) mem
  simp only [spare,reserve,decide_eq_false off,Bool.and_false,Bool.toNat_false,
    decide_eq_true_eq]
  omega

/-- The first internal cell has a vertical through edge. A horizontal
arm must point inwards and has a distinct bend at both of its sides. -/
private theorem joined (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (v h : Bool) (top : cell w.length v h 1 2 ∈ T)
    (mid : cell w.length v h 2 2 ∈ T) (bot : cell w.length v h 3 2 ∈ T)
    (side : cell w.length v h 2 1 ∉ T) (arm : cell w.length v h 2 3 ∈ T) :
    spare T P (cell w.length v h 2 2) = true := by
  let z := cell w.length v h 2 2
  have v2 : 2 ≤ ver T z := by
    have ne : cell w.length v h 1 2 ≠ cell w.length v h 3 2 := by
      intro eq
      have e := congrArg Prod.fst eq
      cases v <;> simp [cell,yAt] at e <;> omega
    have nd : [cell w.length v h 1 2,cell w.length v h 3 2].Nodup := by simp [ne]
    apply Degree.card_le nd
    intro y hy
    rcases List.mem_cons.mp hy with rfl|rest
    · exact List.mem_filter.mpr ⟨top,by cases v <;> simp [z,updn,cell,yAt] <;> omega⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact List.mem_filter.mpr ⟨bot,by cases v <;> simp [z,updn,cell,yAt] <;> omega⟩
  have h1 : hor T z ≤ 1 := by
    apply Degree.card_le (t:=[cell w.length v h 2 3]) (Cells.filtered _ _ L.core.nd)
    intro y hy
    obtain ⟨eq,near⟩ := of_decide_eq_true (List.mem_filter.mp hy).2
    have ne : y.2.val ≠ (xAt h 1).val := by
      intro e
      have same : y = cell w.length v h 2 1 := Prod.ext eq (Fin.ext e)
      exact side (same ▸ (List.mem_filter.mp hy).1)
    apply List.mem_singleton.mpr
    refine Prod.ext eq ?_
    apply Fin.ext
    cases h <;> simp only [z,cell,xAt,Bool.false_eq_true,if_false,if_true] at near ne ⊢ <;> omega
  have pos : 0 < hor T z := List.length_pos_iff_exists_mem.mpr
    ⟨_,List.mem_filter.mpr ⟨arm,by cases h <;> simp [z,lr,cell,xAt] <;> decide⟩⟩
  have a := TightCap.add T z
  have b := coverVer L (x:=z) mid pos
  change spare T P z = true
  have no : ver T z ≠ 1 := by omega
  simp only [spare,reserve,endpt,decide_eq_false no,Bool.false_and,Bool.toNat_false,
    decide_eq_true_eq]
  omega


private def quadrant (v h : Bool) (S : Sites) :=
  (S.filter (fun x => decide (8 ≤ x.1) == v)).filter (fun x => decide (9 ≤ x.2.val) == h)

private theorem near (big : 23 ≤ w.length) (v h : Bool) {i j : Nat}
    (iy : 1 ≤ i) (iy' : i ≤ 4) (ix : 1 ≤ j) (ix' : j ≤ 5)
    {S : Sites} (mem : cell w.length v h i j ∈ S) : cell w.length v h i j ∈ quadrant v h S := by
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · cases v <;> simp [cell,yAt] <;> omega
  · cases h <;> simp [cell,xAt] <;> omega

private theorem edge (big : 23 ≤ w.length) (v h : Bool) {i j : Nat}
    (side : i=1 ∨ j=1) : Corners.rim w (cell w.length v h i j) = true := by
  apply (Corners.rim_iff _ _).mpr
  rcases side with rfl|rfl
  · cases v <;> simp [Border,cell,yAt] <;> omega
  · cases h <;> simp [Border,cell,xAt] <;> omega

private theorem treeRow (L : Incidence.Layout w T P F) {z : Cell 18} (hz : z ∈ T) :
    z.1 < w.length := by
  obtain ⟨a,ha⟩ := (L.core.sub _ hz).1
  exact (List.getElem?_eq_some_iff.mp ha).choose

/-- If the corner is pinned, a neighbour in one of the two incident
sides lies in the tree. Both reflected coordinate choices use the same
argument. -/
private theorem incident (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (v h : Bool) (pin : Marked w (cell w.length v h 1 1)) :
    cell w.length v h 1 2 ∈ T ∨ cell w.length v h 2 1 ∈ T := by
  obtain ⟨q,mem,step⟩ := L.core.dominates _ pin
  have lt := treeRow L mem
  have which : (q.1 = yAt w.length v 1 ∧ q.2.val = (xAt h 2).val) ∨
      (q.1 = yAt w.length v 2 ∧ q.2.val = (xAt h 1).val) := by
    cases v <;> cases h <;>
      simp only [Touch,Forward,Fin.ext_iff,cell,xAt,yAt,Bool.false_eq_true,if_true,if_false] at step ⊢ <;>
      omega
  rcases which with ⟨a,b⟩|⟨a,b⟩
  · have eq : q = cell w.length v h 1 2 := Prod.ext a (Fin.ext b)
    exact .inl (eq ▸ mem)
  · have eq : q = cell w.length v h 2 1 := Prod.ext a (Fin.ext b)
    exact .inr (eq ▸ mem)

/-- An isolated side pin has only one possible support. -/
private theorem inward (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (v h : Bool) (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 3)
    (pins : ∀ y, 1 ≤ y → y ≤ 4 → Marked w (cell w.length v h y 1)) :
    cell w.length v h i 2 ∈ T := by
  obtain ⟨q,mem,step⟩ := L.core.dominates _ (pins i (by omega) (by omega))
  have other (y : Nat) (hy : 1 ≤ y) (hy' : y ≤ 4) :
      q.1 ≠ yAt w.length v y ∨ q.2.val ≠ (xAt h 1).val := by
    by_cases e : q.1 = yAt w.length v y
    · refine .inr (fun eq => ?_)
      have same : q = cell w.length v h y 1 := Prod.ext e (Fin.ext eq)
      exact (L.core.sub _ mem).2 (same.symm ▸ pins y hy hy')
    · exact .inl e
  have a := other (i-1) (by omega) (by omega)
  have b := other (i+1) (by omega) (by omega)
  have which : q.1 = yAt w.length v i ∧ q.2.val = (xAt h 2).val := by
    cases v <;> cases h <;>
      simp only [Touch,Forward,Fin.ext_iff,cell,xAt,yAt,Bool.false_eq_true,if_true,if_false] at a b step ⊢ <;>
      omega
  have eq : q = cell w.length v h i 2 := Prod.ext which.1 (Fin.ext which.2)
  exact eq ▸ mem

private theorem below (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (v h : Bool) (pins : ∀ j, 3 ≤ j → j ≤ 5 → Marked w (cell w.length v h 1 j)) :
    cell w.length v h 2 4 ∈ T := by
  obtain ⟨q,mem,step⟩ := L.core.dominates _ (pins 4 (by decide) (by decide))
  have lt := treeRow L mem
  have other (j : Nat) (hj : 3 ≤ j) (hj' : j ≤ 5) :
      q.1 ≠ yAt w.length v 1 ∨ q.2.val ≠ (xAt h j).val := by
    by_cases e : q.1 = yAt w.length v 1
    · refine .inr (fun eq => ?_)
      have same : q = cell w.length v h 1 j := Prod.ext e (Fin.ext eq)
      exact (L.core.sub _ mem).2 (same.symm ▸ pins j hj hj')
    · exact .inl e
  have a := other 3 (by decide) (by decide)
  have b := other 5 (by decide) (by decide)
  have which : q.1 = yAt w.length v 2 ∧ q.2.val = (xAt h 4).val := by
    cases v <;> cases h <;>
      simp only [Touch,Forward,Fin.ext_iff,cell,xAt,yAt,Bool.false_eq_true,if_true,if_false] at a b step ⊢ <;>
      omega
  have eq : q = cell w.length v h 2 4 := Prod.ext which.1 (Fin.ext which.2)
  exact eq ▸ mem


private theorem qLength (v h : Bool) (a b : Sites) :
    (quadrant v h (a++b)).length = (quadrant v h a).length + (quadrant v h b).length := by
  simp only [quadrant,List.filter_append,List.length_append]

private theorem corner (L : Incidence.Layout w T P F) (big : 23 ≤ w.length) (v h : Bool) :
    2 ≤ (quadrant v h (remaining w T P F)).length := by
  apply Nat.le_of_not_gt
  intro cheap
  unfold remaining at cheap
  rw [qLength,qLength] at cheap
  let r := quadrant v h (F.filter (Corners.rim w))
  have onEdge (i j : Nat) (iy : 1 ≤ i) (iy' : i ≤ 4) (ix : 1 ≤ j) (ix' : j ≤ 5)
      (side : i=1 ∨ j=1) (free : ¬Marked w (cell w.length v h i j)) :
      cell w.length v h i j ∈ r := by
    have lt : (cell w.length v h i j).1 < w.length := by
      cases v <;> simp [cell,yAt] <;> omega
    exact near big v h iy iy' ix ix' (List.mem_filter.mpr
      ⟨(L.free _).mpr ⟨⟨_,List.getElem?_eq_getElem lt⟩,free⟩,edge big v h side⟩)
  have pin : Marked w (cell w.length v h 1 1) := by
    apply Classical.byContradiction
    intro free
    have rim := onEdge 1 1 (by decide) (by decide) (by decide) (by decide) (.inl rfl) free
    have off : cell w.length v h 1 1 ∉ T := by
      intro z
      apply Tight.noCorner L.core z
      constructor
      · cases v <;> simp [cell,yAt] <;> omega
      · cases h <;> simp [cell,xAt] <;> decide
    have miss : cell w.length v h 1 1 ∈ quadrant v h (F.filter (fun x => !decide (x ∈ T))) := by
      refine near big v h (by decide) (by decide) (by decide) (by decide)
        (List.mem_filter.mpr ⟨?_,by simp [off]⟩)
      exact (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp rim).1).1).1
    have a := List.length_pos_of_mem rim
    have b := List.length_pos_of_mem miss
    unfold r at a
    omega
  have both (i j : Nat) (iy : 1 ≤ i) (iy' : i ≤ 4) (ix : 1 ≤ j) (ix' : j ≤ 5)
      (z : cell w.length v h i j ∈ T) (bonus : spare T P (cell w.length v h i j) = true)
      {q : Cell 18} (hq : q ∈ r) : False := by
    have charged := near big v h iy iy' ix ix' (List.mem_filter.mpr ⟨z,bonus⟩)
    have a := List.length_pos_of_mem hq
    have b := List.length_pos_of_mem charged
    unfold r at a
    omega
  rcases incident L big v h pin with top|side
  · have rim := onEdge 1 2 (by decide) (by decide) (by decide) (by decide)
      (.inl rfl) (L.core.sub _ top).2
    have unique (i j : Nat) (iy : 1 ≤ i) (iy' : i ≤ 4) (ix : 1 ≤ j) (ix' : j ≤ 5)
        (side : i=1 ∨ j=1) (ne : j ≠ 2) : Marked w (cell w.length v h i j) := by
      apply Classical.byContradiction
      intro free
      have second := onEdge i j iy iy' ix ix' side free
      have diff : cell w.length v h 1 2 ≠ cell w.length v h i j := by
        intro eq
        have e := congrArg (fun z : Cell 18 => z.2.val) eq
        cases h <;> simp only [cell,xAt,Bool.false_eq_true,if_false,if_true] at e <;> omega
      have nd : [cell w.length v h 1 2,cell w.length v h i j].Nodup := by simp [diff]
      have lower : 2 ≤ r.length := by
        apply Degree.card_le nd
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl <;> assumption
      unfold r at lower
      omega
    have pins (i : Nat) (a : 1 ≤ i) (b : i ≤ 4) : Marked w (cell w.length v h i 1) :=
      unique i 1 a b (by decide) (by decide) (.inr rfl) (by decide)
    have mid := inward L big v h 2 (by decide) (by decide) pins
    have bot := inward L big v h 3 (by decide) (by decide) pins
    by_cases arm : cell w.length v h 2 3 ∈ T
    · have absent : cell w.length v h 2 1 ∉ T :=
        fun z => (L.core.sub _ z).2 (pins 2 (by decide) (by decide))
      exact both 2 2 (by decide) (by decide) (by decide) (by decide) mid
        (joined L big v h top mid bot absent arm) rim
    · have rowPins (j : Nat) (a : 3 ≤ j) (b : j ≤ 5) : Marked w (cell w.length v h 1 j) :=
        unique 1 j (by decide) (by decide) (by omega) b (.inl rfl) (by omega)
      have y := below L big v h rowPins
      have absent : cell w.length v h 1 4 ∉ T :=
        fun z => (L.core.sub _ z).2 (rowPins 4 (by decide) (by decide))
      exact both 2 4 (by decide) (by decide) (by decide) (by decide) y
        (thin L big v h 4 (.inr rfl) y absent (fun _ => arm)) rim
  · have rim := onEdge 2 1 (by decide) (by decide) (by decide) (by decide)
      (.inr rfl) (L.core.sub _ side).2
    have off : cell w.length v h 1 1 ∉ T := fun z => (L.core.sub _ z).2 pin
    exact both 2 1 (by decide) (by decide) (by decide) (by decide) side
      (thin L big v h 1 (.inl rfl) side off (fun h => by omega)) rim


private theorem splitQuad (S : Sites) :
    (quadrant false false S).length + (quadrant false true S).length +
    (quadrant true false S).length + (quadrant true true S).length = S.length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    cases a : decide (8 ≤ x.1) <;> cases b : decide (9 ≤ x.2.val) <;>
      simp only [quadrant,List.filter_cons,a,b,List.length_cons,(show (true == true) = true by decide),
        (show (true == false) = false by decide),(show (false == true) = false by decide),
        (show (false == false) = true by decide),
        Bool.false_eq_true,if_true,if_false] at ih ⊢ <;> omega

/-- No run assumption is needed to bound the number of reserved
endpoints by the net fee after the four corners are accounted for. -/
private theorem endpointBound (L : Incidence.Layout w T P F) (big : 23 ≤ w.length) :
    (T.filter (reserve T)).length + 6 ≤ total w T := by
  have a := budget L
  have b := splitQuad (remaining w T P F)
  have c := corner L big false false
  have d := corner L big false true
  have e := corner L big true false
  have f := corner L big true true
  omega

/-- A single edge per specified column suffices. The edges need not
belong to the same pair of rows. -/
theorem costOfColumns (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (cols : ∀ i : Fin 18, i.val%3=1 → ∃ t : Nat, (t,i) ∈ T ∧ (t+1,i) ∈ T) :
    18 ≤ total w T := by
  have rep (j : Fin 12) : target j ∈ (T.filter (reserve T)).map (tag T) := by
    let i : Fin 18 := ⟨3*(j.val/2)+1,by omega⟩
    have mod : i.val%3=1 := by simp only [i]; omega
    obtain ⟨t,a,b⟩ := cols i mod
    obtain ⟨⟨x,hx,cx,ax,_⟩,⟨y,hy,cy,ay,_⟩⟩ := extremities L a b
    have mem (x : Cell 18) (hx : x ∈ points T) (cx : x.2=i) :
        x ∈ T.filter (reserve T) := by
      obtain ⟨h,e⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨h,by simp [reserve,e,cx,mod]⟩
    by_cases e : j.val%2=0
    · exact List.mem_map.mpr ⟨x,mem _ hx cx,by simp [tag,target,cx,ax,e,i]⟩
    · exact List.mem_map.mpr ⟨y,mem _ hy cy,by simp [tag,target,cy,ay,e,i]⟩
  have nd : ((List.finRange 12).map target).Nodup := by decide
  have cmp : ((List.finRange 12).map target).length ≤ ((T.filter (reserve T)).map (tag T)).length := by
    apply Degree.card_le nd
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact rep j
  simp only [List.length_map,List.length_finRange] at cmp
  have net := endpointBound L big
  omega

/-- The sparse-row estimate forces the required edges whenever the fee
is below eighteen, starting at height twenty-three. -/
theorem cost (L : Incidence.Layout w T P F)
    (high : 23 ≤ w.length) (many : 72 < countWord w) : 18 ≤ total w T := by
  apply Nat.le_of_not_gt
  intro cheap
  exact (Nat.not_lt_of_ge (costOfColumns L high (SparseRow.run L high many (by omega)))) cheap

/-- The exact fee is congruent to two modulo three. Hence a fee of at
least eighteen means at least twenty and excludes both top weights. -/
theorem upper (j m : Nat) (pos : 0 < j) (high : 23 ≤ m) :
    optimum 18 j m + 6 ≤ 12*m := by
  obtain ⟨w,len,h,num⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases many : 72 < countWord w
  · obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
    have a := cost L (by omega) many
    have b := RowLedger.identity L
    omega
  · omega

end Strip.CornerCap
