import Strip.ForkRelease
import Strip.SparseRow

/-!
# Twelve residual units beyond the standard vertical endpoints

Use the degree argument from CornerCap together with the unused contacts
in SparseRow. Each free cell outside the tree now contributes two units.
At a pin supported by two opposite neighbours, no right angle can
consume that contact, so at least one further unit is available.

The four corner windows each supply three units after the six pairs
of standard vertical endpoints have been reserved. Subtracting the
two units from the tree degree sum gives 12 + 12 - 2 = 22. A cheaper
layout would have fee at most 20 by congruence. At height at least 28,
three times this fee is at most 60, less than twice the height plus
six, so SparseRow supplies the six required vertical edges.
-/
namespace Strip.ForkCap
open Grid Prune Cells RowLedger CornerGrid CornerCost TreeCount Angles TightCap ForkWindow
set_option maxHeartbeats 3000000
variable {w : Board} {T P F : Sites}

/- Extend the reflected coordinate calculations of CornerGrid through
the eighth row and column so that neighbours on the ninth can be read. -/
private theorem tallZero (K : Strip.Core.Critical w T) (c : Nat) :
    X T w.length c = 0 := by
  by_cases pos : 0 < X T w.length c
  · obtain ⟨i,_,h⟩ := (seen T w.length c).mp pos
    obtain ⟨a,e⟩ := (K.sub _ h).1
    simp at e
  · omega

private theorem readBit (K : Strip.Core.Critical w T) (v h : Bool)
    (i j : Nat) (ip : 0 < i) (jp : 0 < j) :
    (mark w.length T v h i j).toNat = X T (yAt w.length v i) ((xAt h j).val+1) := by
  have bd := bit K.nd (yAt w.length v i) ((xAt h j).val+1)
  have mem := present K.nd (yAt w.length v i) (xAt h j)
  simp only [mark,cell,ip,jp,true_and,← mem]
  by_cases eq : X T (yAt w.length v i) ((xAt h j).val+1) = 1 <;> simp [eq] <;> omega

private theorem vertical (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 8) (jl : 0 < j) :
    let y := yAt w.length v i
    let c := (xAt h j).val+1
    let z := mark w.length T v h
    (z (i-1) j).toNat + (z (i+1) j).toNat =
      (if y = 0 then 0 else X T (y-1) c) + X T (y+1) c := by
  dsimp only
  rw [readBit K v h (i+1) j (by omega) jl]
  by_cases one : i = 1
  · subst i
    cases v
    · simp [mark, yAt]
    · rw [if_neg (by simp [yAt]; omega)]
      have e : w.length-1+1 = w.length := by omega
      simp [mark,yAt,e,tallZero K,Nat.sub_sub]
  · rw [readBit K v h (i-1) j (by omega) jl,if_neg (by cases v <;> simp [yAt] <;> omega)]
    cases v <;> simp only [yAt, Bool.false_eq_true, if_false, if_true]
    · rw [show i+1-1 = i-1+1 by omega]
    · rw [show w.length-(i-1) = w.length-i+1 by omega, Nat.sub_sub, Nat.add_comm]

private theorem horRead (K : Strip.Core.Critical w T)
    (v h : Bool) {i j : Nat} (il : 0 < i) (jl : 0 < j) (jh : j ≤ 8) :
    let y := yAt w.length v i
    let c := (xAt h j).val
    let z := mark w.length T v h
    (z i (j-1)).toNat + (z i (j+1)).toNat = X T y c + X T y (c+2) := by
  dsimp only
  rw [readBit K v h i (j+1) il (by omega)]
  by_cases one : j = 1
  · subst j
    cases h
    · simp [mark,xAt,outside T _ 0 (.inl rfl)]
    · simp [mark,xAt]
      change X T (yAt w.length v i) 17 = X T (yAt w.length v i) 17 + X T (yAt w.length v i) 19
      rw [outside T _ 19 (.inr (by decide)), Nat.add_zero]
  · rw [readBit K v h i (j-1) il (by omega)]
    cases h
    · rw [show (xAt false (j-1)).val+1 = (xAt false j).val by simp [xAt]; omega,
        show (xAt false (j+1)).val+1 = (xAt false j).val+2 by simp [xAt]; omega]
    · rw [show (xAt true (j-1)).val+1 = (xAt true j).val+2 by simp [xAt]; omega,
        show (xAt true (j+1)).val+1 = (xAt true j).val by simp [xAt]; omega,Nat.add_comm]

private theorem noBlock (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 8) (jl : 0 < j) (jh : j ≤ 8) :
    let z := mark w.length T v h
    z i j = true → z (i+1) j = true → z i (j+1) = true → z (i+1) (j+1) = false := by
  simp only [mark, decide_eq_true_eq,decide_eq_false_iff_not]
  rintro ⟨_,_,a⟩ ⟨_,_,b⟩ ⟨_,_,c⟩ ⟨_,_,d⟩
  have vert : yAt w.length v i + 1 = yAt w.length v (i+1) ∨
      yAt w.length v (i+1) + 1 = yAt w.length v i := by cases v <;> simp [yAt] <;> omega
  have hor : (xAt h j).val + 1 = (xAt h (j+1)).val ∨
      (xAt h (j+1)).val + 1 = (xAt h j).val := by cases h <;> simp [xAt] <;> omega
  apply Chart.square K a b c d
  · exact vert.elim (fun e => .inl (.inl ⟨e,rfl⟩)) (fun e => .inr (.inl ⟨e,rfl⟩))
  · exact hor.elim (fun e => .inl (.inr ⟨rfl,e⟩)) (fun e => .inr (.inr ⟨rfl,e⟩))
  · exact hor.elim (fun e => .inl (.inr ⟨rfl,e⟩)) (fun e => .inr (.inr ⟨rfl,e⟩))
  · exact vert.elim (fun e => .inl (.inl ⟨e,rfl⟩)) (fun e => .inr (.inl ⟨e,rfl⟩))
  · intro eq
    have same : yAt w.length v i = yAt w.length v (i+1) := congrArg Prod.fst eq
    omega
  · intro eq
    have same : yAt w.length v (i+1) = yAt w.length v i := congrArg Prod.fst eq
    omega

/-- Reserve all vertical endpoints in standard columns, including any
that happen to lie within a corner. -/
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

private def unused (T : Sites) (z : Cell 18) :=
  decide (0 < extra T z)

private def loose (T : Sites) (z : Cell 18) :=
  !decide (z ∈ T)

/-- The bend count and the unused pin contacts share a common bound
by the total number of duplicate supports. -/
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

/-- This list is a multiset of units. A point occurs twice when it
is paid by two separate terms in the budget. -/
private def remaining (w : Board) (T P F : Sites) :=
  T.filter (Corners.rim w) ++ T.filter (spare T P) ++
    P.filter (unused T) ++ F.filter (loose T) ++ F.filter (loose T)

private theorem budget (L : Incidence.Layout w T P F) :
    (T.filter (reserve T)).length + (remaining w T P F).length ≤ total w T + 2 := by
  have c := RowLedger.sum_eq L
  have d := residual L
  have e := TreeCount.twice L.core L.ne
  unfold edges at e
  have f := sumBound L T (fun _ z => z)
  have inside : T.length ≤ (F.filter (fun z => decide (z ∈ T))).length := by
    apply Degree.card_le L.core.nd
    intro x hx
    exact List.mem_filter.mpr ⟨(L.free _).mpr (L.core.sub _ hx),decide_eq_true hx⟩
  have partition := Cells.partition_length (fun z => decide (z ∈ T)) F
  unfold Incidence.cost at c
  simp only [remaining,List.length_append]
  unfold loose
  omega

/-- Split after row eight and column nine. The split need only
separate the four charged regions and may be asymmetric. -/
private def quadrant (v h : Bool) (S : Sites) :=
  (S.filter (fun x => decide (8 ≤ x.1) == v)).filter (fun x => decide (9 ≤ x.2.val) == h)

private theorem near (big : 23 ≤ w.length) (v h : Bool) {i j : Nat}
    (iy : 1 ≤ i) (iy' : i ≤ 8) (ix : 1 ≤ j) (ix' : j ≤ 8)
    {S : Sites} (mem : cell w.length v h i j ∈ S) : cell w.length v h i j ∈ quadrant v h S := by
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · cases v <;> simp [cell,yAt] <;> omega
  · cases h <;> simp [cell,xAt] <;> omega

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

/-- An injective selection of positions cannot use more than the
available number of units even when a position is charged twice. -/
private theorem sumCount (ps : List Point) (nd : ps.Nodup) (f : Point → Cell 18)
    (inj : ∀ x ∈ ps, ∀ y ∈ ps, f x = f y → x = y) (S : Sites) :
    (ps.map fun x => S.count (f x)).sum ≤ S.length := by
  induction S with
  | nil =>
    clear nd inj
    induction ps with
    | nil => simp
    | cons p ps ih => simpa using ih
  | cons y S ih =>
    have diff (ts : List Point) :
        (ts.map fun x => (y::S).count (f x)).sum =
        (ts.map fun x => S.count (f x)).sum + (ts.filter fun x => y == f x).length := by
      induction ts with
      | nil => rfl
      | cons p ts sub =>
        rw [List.map_cons,List.sum_cons,sub]
        cases e : y == f p <;> simp only [List.map_cons,List.sum_cons,List.count_cons,
          List.filter_cons,e,if_false,if_true,List.length_cons,Bool.false_eq_true] <;> omega
    have each : (ps.filter fun x => y == f x).length ≤ 1 := by
      by_cases pos : 0 < (ps.filter fun x => y == f x).length
      · obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp pos
        obtain ⟨a,b⟩ := List.mem_filter.mp hp
        apply Degree.card_le (t:=[p]) (Cells.filtered _ _ nd)
        intro q hq
        obtain ⟨c,d⟩ := List.mem_filter.mp hq
        exact List.mem_singleton.mpr (inj _ c _ a ((eq_of_beq d).symm.trans (eq_of_beq b)))
      · omega
    rw [diff,List.length_cons]
    omega

private def payment (w : Board) (T P F : Sites) (v h : Bool) (p : Point) :=
  (quadrant v h (remaining w T P F)).count (cell w.length v h p.1 p.2)

private theorem within (p : Point) (hp : p ∈ cells) :
    1 ≤ p.1 ∧ p.1 ≤ 8 ∧ 1 ≤ p.2 ∧ p.2 ≤ 8 := by
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
  have bound (k : Nat) (hk : k ∈ axis) : 1 ≤ k ∧ k ≤ 8 := by
    simp [axis] at hk
    omega
  exact ⟨(bound _ hi).1,(bound _ hi).2,bound _ hj⟩

private theorem limited (w : Board) (T P F : Sites) (big : 23 ≤ w.length) (v h : Bool) :
    (cells.map (payment w T P F v h)).sum ≤ (quadrant v h (remaining w T P F)).length := by
  unfold payment
  apply sumCount _ (by decide) (fun p => cell w.length v h p.1 p.2)
  intro p hp q hq eq
  have a := within p hp
  have b := within q hq
  apply Prod.ext
  · have t := congrArg Prod.fst eq
    cases v <;> simp [cell,yAt] at t <;> omega
  · have t := congrArg (fun z : Cell 18 => z.2.val) eq
    cases h <;> simp only [cell,xAt,Bool.false_eq_true,if_true,if_false] at t <;> omega

private theorem xhor (T : Sites) (t : Nat) (i : Fin 18) :
    hor T (t,i) = X T t i.val + X T t (i.val+2) := by
  unfold hor lr X
  induction T with
  | nil => rfl
  | cons p T ih =>
    simp only [List.filter_cons,decide_eq_true_eq] at ih ⊢
    repeat' first | split | rw [List.length_cons] | omega

/-- An angle requires a support on each axis. -/
private theorem emptyBends (T : Sites) (x : Cell 18) (sep : ver T x = 0 ∨ hor T x = 0) :
    bends T x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨_,a,b,c,d⟩ := mem_bends.mp hy
  have v : 0 < ver T x := List.length_pos_iff_exists_mem.mpr
    ⟨colArm x y,List.mem_filter.mpr ⟨d,decide_eq_true ⟨rfl,a⟩⟩⟩
  have h : 0 < hor T x := List.length_pos_iff_exists_mem.mpr
    ⟨rowArm x y,List.mem_filter.mpr ⟨c,decide_eq_true ⟨rfl,b⟩⟩⟩
  omega

private theorem arithmetic (r c t u d l e : Bool) (f v z : Nat)
    (vert : v = u.toNat + d.toNat) (horizontal : z = l.toNat + e.toNat)
    (ne : t = true → 1 ≤ v+z)
    (empty : t = false → v+z = 0 → 2 ≤ f)
    (double : t = false → (v = 0 ∨ z = 0) → v+z = 2 → 1 ≤ f)
    (rim : r = true → t = true → 1 ≤ f)
    (extra : t = true → z ≤ 1 → (v = 0 ∨ c = false ∧ v ≤ 1 ∨ v = 2 ∧ 0 < z) →
      1 ≤ f ∧ (r = true → 2 ≤ f)) :
    localRule r c t (decide (1 ≤ f)) (decide (2 ≤ f)) u d l e := by
  unfold localRule
  simp only [decide_eq_true_eq]
  refine ⟨?_,?_,?_,?_,by omega,rim,?_⟩
  · intro a
    have := ne a
    cases u <;> cases d <;> cases l <;> cases e <;> simp at * <;> omega
  · rintro a rfl rfl rfl rfl
    exact empty a (by simp_all)
  · rintro a rfl rfl rfl rfl
    exact double a (.inr (by simp_all)) (by simp_all)
  · rintro a rfl rfl rfl rfl
    exact double a (.inl (by simp_all)) (by simp_all)
  · intro a b k
    apply extra a
    · cases l <;> cases e <;> simp_all
    · rcases k with ⟨rfl,rfl⟩ | ⟨cc,ct⟩ | ⟨rfl,rfl,ht⟩
      · exact .inl (by simp_all)
      · exact .inr (.inl ⟨cc,by cases u <;> cases d <;> simp_all⟩)
      · exact .inr (.inr ⟨by simp_all,by cases l <;> cases e <;> simp_all⟩)

/-- Read the two charge flags from an actual board. All support and
degree tests concern the actual neighbours, including on the far cuts. -/
private theorem localFee (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (v h : Bool) {i j : Nat}
    (il : 0 < i) (ih : i ≤ 8) (jl : 0 < j) (jh : j ≤ 8) :
    let x := mark w.length T v h
    let f := payment w T P F v h
    localRule (decide (i=1 ∨ j=1)) (decide (j%3=2)) (x i j) (flag f 1 i j) (flag f 2 i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)) := by
  let z := cell w.length v h i j
  let A := mark w.length T v h
  let f := payment w T P F v h
  have eq : A i j = true ↔ z ∈ T := by simp [A,z,mark,il,jl]
  have de := TightCap.add T z
  have site : Here w z := by
    have lt : z.1 < w.length := by cases v <;> simp [z,cell,yAt] <;> omega
    exact ⟨_,List.getElem?_eq_getElem lt⟩
  have off (no : A i j = false) : z ∉ T := by intro a; simp [no] at *; exact eq a
  have vr : ver T z = (A (i-1) j).toNat + (A (i+1) j).toNat := by
    have a := vertical L.core (by omega) v h il ih jl
    have b := xhor T (yAt w.length v i) (xAt h j)
    have c := four T (yAt w.length v i) (xAt h j)
    simp only [z,cell,A] at de a ⊢
    omega
  have hr : hor T z = (A i (j-1)).toNat + (A i (j+1)).toNat := by
    exact (xhor T _ _).trans (horRead L.core v h il jl jh).symm
  let g := fun S : Sites => (quadrant v h S).count z
  have pay : f (i,j) = g (T.filter (Corners.rim w)) + g (T.filter (spare T P)) +
      g (P.filter (unused T)) + g (F.filter (loose T)) + g (F.filter (loose T)) := by
    simp only [f,payment,g,z,quadrant,remaining,List.filter_append,List.count_append]
  have pos {S : Sites} (mem : z ∈ S) : 1 ≤ g S :=
    List.count_pos_iff.mpr (near big v h il ih jl jh mem)
  have side (r : decide (i=1 ∨ j=1) = true) (t : z ∈ T) :
      1 ≤ g (T.filter (Corners.rim w)) := by
    apply pos
    refine List.mem_filter.mpr ⟨t,(Corners.rim_iff _ _).mpr ?_⟩
    rcases of_decide_eq_true r with rfl|rfl
    · cases v <;> simp [z,cell,Border,yAt] <;> omega
    · cases h <;> simp [z,cell,Border,xAt] <;> omega
  apply arithmetic _ _ (A i j) _ _ _ _ (f (i,j)) _ _ vr hr
  · intro t
    rw [← de]
    exact treeNeed L (by omega) (eq.mp t)
  · intro no zero
    have free : Free w z := ⟨site,fun m => by have := supported L.core m; omega⟩
    have a := pos (S:=F.filter (loose T)) (List.mem_filter.mpr
      ⟨(L.free _).mpr free,by simp [loose,off no]⟩)
    omega
  · intro no sep two
    have pin : z ∈ P := by
      apply (L.marks _).mpr
      apply Classical.byContradiction
      intro bad
      have := unsupported L.core ⟨site,bad⟩ (off no)
      omega
    have empty := emptyBends T z sep
    have a := pos (S:=P.filter (unused T)) (List.mem_filter.mpr
      ⟨pin,by simp only [unused,extra,empty,List.length_nil,decide_eq_true_eq]; omega⟩)
    omega
  · intro r t
    have := side r (eq.mp t)
    omega
  · intro t small which
    have tree := eq.mp t
    have unreserved : reserve T z = false := by
      have centre : z.2.val%3=1 ↔ j%3=2 := by
        cases h <;> simp only [z,cell,xAt,Bool.false_eq_true,if_false,if_true] <;> omega
      simp only [reserve,endpt,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
      simp only [decide_eq_false_iff_not] at which
      omega
    have sp : spare T P z = true := by
      have a := covered L tree
      have b := coverVer L tree
      simp only [spare,unreserved,Bool.toNat_false,decide_eq_true_eq]
      omega
    have extra := pos (S:=T.filter (spare T P)) (List.mem_filter.mpr ⟨tree,sp⟩)
    exact ⟨by omega,fun r => by have := side r tree; omega⟩

/-- Only the five possible starting positions in the nine-column
window enter the local proof. -/
private def NoFork (w : Board) (T : Sites) : Prop :=
  ∀ v h : Bool, ∀ j : Nat, 1 ≤ j → j ≤ 5 → prohibit (mark w.length T v h) j

/-- Each quadrant must contribute three units after reserving all
vertical endpoints on standard columns, even those inside this corner. -/
private theorem corner (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (fork : NoFork w T) (v h : Bool) :
    3 ≤ (quadrant v h (remaining w T P F)).length := by
  let f := payment w T P F v h
  let A := mark w.length T v h
  have all (p : Nat → Prop) (a : ∀ i, 0 < i → i ≤ 8 → p i) : eight p :=
    ⟨⟨a 1 (by decide) (by decide),a 2 (by decide) (by decide),
      a 3 (by decide) (by decide),a 4 (by decide) (by decide),
      a 5 (by decide) (by decide),a 6 (by decide) (by decide),
      a 7 (by decide) (by decide)⟩,a 8 (by decide) (by decide)⟩
  have ok : claim A (flag f 1) (flag f 2) := by
    refine ⟨?_,all _ ?_,all _ ?_,fork v h 1 (by decide) (by decide),
      fork v h 2 (by decide) (by decide),fork v h 3 (by decide) (by decide),
      fork v h 4 (by decide) (by decide),fork v h 5 (by decide) (by decide)⟩
    · exact (CornerGrid.localRules L (by omega) (by omega) v h).1
    · intro i _ _
      simp [A,mark]
    · intro i il ih
      apply all
      intro j jl jh
      exact ⟨noBlock L.core (by omega) v h il ih jl jh,
        localFee L big many v h il ih jl jh⟩
  exact Nat.le_trans ((credit _ _).2.2 (result _ _ _ ok)) (limited w T P F big v h)

/-- No run assumption is needed to bound the number of reserved
endpoints by the net fee after the four corners are accounted for. -/
private theorem endpointBound (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (fork : NoFork w T) :
    (T.filter (reserve T)).length + 10 ≤ total w T := by
  have a := budget L
  have b := splitQuad (remaining w T P F)
  have c := corner L big many fork false false
  have d := corner L big many fork false true
  have e := corner L big many fork true false
  have f := corner L big many fork true true
  omega

/-- A single edge per specified column suffices. The edges need not
belong to the same pair of rows. -/
private theorem costOfColumns (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (fork : NoFork w T)
    (cols : ∀ i : Fin 18, i.val%3=1 → ∃ t : Nat, (t,i) ∈ T ∧ (t+1,i) ∈ T) :
    22 ≤ total w T := by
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
  have net := endpointBound L big many fork
  omega

/-- The critical layout and the original minimality hypothesis suffice.
The window condition follows from the original single-pin releases. -/
theorem cost (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (high : 28 ≤ w.length) (many : 72 < countWord w) : 22 ≤ total w T := by
  apply Nat.le_of_not_gt
  intro cheap
  have eq := RowLedger.identity L
  have cols := SparseRow.standard L (by omega) (by omega) (by omega)
  have a := costOfColumns L (by omega) many (ForkRelease.forbid L h many (by omega)) cols
  omega

/-- A fee of at least twenty-two implies at least twenty-three by the exact count.
Odd heights in this interval start at twenty-nine. -/
theorem upper (m : Nat) (high : 28 ≤ m) :
    optimum 18 3 m + 7 ≤ 12*m := by
  obtain ⟨w,len,h,num⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  by_cases many : 72 < countWord w
  · obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
    have a := cost L h (by omega) many
    have b := RowLedger.identity L
    omega
  · omega

end Strip.ForkCap
