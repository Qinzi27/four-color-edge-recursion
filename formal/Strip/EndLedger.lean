import Strip.SideFork
import Strip.ForkRelease
import Strip.SixWindow
import Strip.TightCap

/-!
# Reserving the two opposite ends of a width-eighteen board

The local degree calculation and the six-unit corner proof supply
the bounds in SixCap. The split keeps precisely the charged eight by
eight corner boxes, so the rows between the end regions are available
separately. The units are counted with multiplicity throughout.
-/
namespace Strip.EndLedger
open Grid Prune Cells RowLedger CornerGrid CornerCost TreeCount Angles TightCap SixWindow
set_option maxHeartbeats 3000000
variable {w : Board} {T P F : Sites}

/- Extend the reflected coordinate calculations of CornerGrid through
the eleventh row. An adjacent pair of columns can start as late as
column seventeen. -/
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

theorem vertical (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 11) (jl : 0 < j) :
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

theorem noBlock (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 11) (jl : 0 < j) (jh : j ≤ 17) :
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

def spare (T P : Sites) (z : Cell 18) : Bool :=
  decide (degree T z < 2 + turn T P z)

private theorem sumBound (L : Incidence.Layout w T P F) (S : Sites)
    (sub : ∀ z ∈ S, z ∈ T) :
    (S.map (degree T)).sum + (S.filter (spare T P)).length ≤
      2*S.length + (S.map (turn T P)).sum := by
  induction S with
  | nil => simp
  | cons z S ih =>
    have tail := ih (fun x h => sub x (List.mem_cons.mpr (.inr h)))
    have e := localBound L (sub z (by simp))
    have unit : degree T z + (spare T P z).toNat ≤ 2 + turn T P z := by
      by_cases lt : degree T z < 2 + turn T P z <;>
        simp only [spare,lt,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega
    have len (f : Cell 18 → Bool) : ((z::S).filter f).length =
        (f z).toNat + (S.filter f).length := by
      cases h : f z <;> simp [List.filter,h,Nat.add_comm]
    simp only [len,List.map_cons,List.sum_cons,List.length_cons]
    omega

def unused (T : Sites) (z : Cell 18) :=
  decide (0 < extra T z)

def loose (T : Sites) (z : Cell 18) :=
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
def remaining (w : Board) (T P F : Sites) :=
  T.filter (Corners.rim w) ++ T.filter (spare T P) ++
    P.filter (unused T) ++ F.filter (loose T) ++ F.filter (loose T)

theorem budget (L : Incidence.Layout w T P F) :
    (remaining w T P F).length ≤ total w T + 2 := by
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

/-- The first d inward rows, counted from the indicated end. -/
def band (m d : Nat) (v : Bool) (S : Sites) :=
  S.filter fun x => if v then decide (m ≤ x.1+d) else decide (x.1 < d)

/-- Exact corner boxes, leaving the middle two columns uncharged. -/
def quadrant (m : Nat) (v h : Bool) (S : Sites) :=
  (band m 8 v S).filter fun x => if h then decide (10 ≤ x.2.val) else decide (x.2.val < 8)

theorem near (big : 23 ≤ w.length) (v h : Bool) {i j : Nat}
    (iy : 1 ≤ i) (iy' : i ≤ 8) (ix : 1 ≤ j) (ix' : j ≤ 8)
    {S : Sites} (mem : cell w.length v h i j ∈ S) : cell w.length v h i j ∈ quadrant w.length v h S := by
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · cases v <;> simp [cell,yAt] <;> omega
  · cases h <;> simp [cell,xAt] <;> omega

/-- An injective selection of positions cannot use more than the
available number of units even when a position is charged twice. -/
theorem sumCount (ps : List Point) (nd : ps.Nodup) (f : Point → Cell 18)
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

def payment (w : Board) (T P F : Sites) (v h : Bool) (p : Point) :=
  (quadrant w.length v h (remaining w T P F)).count (cell w.length v h p.1 p.2)

theorem within (p : Point) (hp : p ∈ cells) :
    1 ≤ p.1 ∧ p.1 ≤ 8 ∧ 1 ≤ p.2 ∧ p.2 ≤ 8 := by
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
  have bound (k : Nat) (hk : k ∈ axis) : 1 ≤ k ∧ k ≤ 8 := by
    simp [axis] at hk
    omega
  exact ⟨(bound _ hi).1,(bound _ hi).2,bound _ hj⟩

private theorem limited (w : Board) (T P F : Sites) (big : 23 ≤ w.length) (v h : Bool) :
    (cells.map (payment w T P F v h)).sum ≤ (quadrant w.length v h (remaining w T P F)).length := by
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

theorem xhor (T : Sites) (t : Nat) (i : Fin 18) :
    hor T (t,i) = X T t i.val + X T t (i.val+2) := by
  unfold hor lr X
  induction T with
  | nil => rfl
  | cons p T ih =>
    simp only [List.filter_cons,decide_eq_true_eq] at ih ⊢
    repeat' first | split | rw [List.length_cons] | omega

/-- An angle requires a support on each axis. -/
theorem emptyBends (T : Sites) (x : Cell 18) (sep : ver T x = 0 ∨ hor T x = 0) :
    bends T x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨_,a,b,c,d⟩ := mem_bends.mp hy
  have v : 0 < ver T x := List.length_pos_iff_exists_mem.mpr
    ⟨colArm x y,List.mem_filter.mpr ⟨d,decide_eq_true ⟨rfl,a⟩⟩⟩
  have h : 0 < hor T x := List.length_pos_iff_exists_mem.mpr
    ⟨rowArm x y,List.mem_filter.mpr ⟨c,decide_eq_true ⟨rfl,b⟩⟩⟩
  omega

theorem arithmetic (r t u d l e : Bool) (f v z : Nat)
    (vert : v = u.toNat + d.toNat) (horizontal : z = l.toNat + e.toNat)
    (ne : t = true → 1 ≤ v+z)
    (empty : t = false → v+z = 0 → 2 ≤ f)
    (double : t = false → (v = 0 ∨ z = 0) → v+z = 2 → 1 ≤ f)
    (rim : r = true → t = true → 1 ≤ f)
    (extra : t = true → (v = 1 ∨ z = 1) →
      1 ≤ f ∧ (r = true → 2 ≤ f)) :
    rule r t (decide (1 ≤ f)) (decide (2 ≤ f)) u d l e := by
  unfold rule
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
  · intro a k
    apply extra a
    rcases k with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all

/-- Read the two charge flags from an actual board. All support and
degree tests concern the actual neighbours, including on the far cuts. -/
private theorem localFee (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (v h : Bool) {i j : Nat}
    (il : 0 < i) (ih : i ≤ 8) (jl : 0 < j) (jh : j ≤ 8) :
    let x := mark w.length T v h
    let f := payment w T P F v h
    rule (decide (i=1 ∨ j=1)) (x i j) (flag f 1 i j) (flag f 2 i j)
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
    have a := vertical L.core (by omega) v h il (by omega) jl
    have b := xhor T (yAt w.length v i) (xAt h j)
    have c := RowLedger.four T (yAt w.length v i) (xAt h j)
    simp only [z,cell,A] at de a ⊢
    omega
  have hr : hor T z = (A i (j-1)).toNat + (A i (j+1)).toNat := by
    exact (xhor T _ _).trans (horRead L.core v h il jl jh).symm
  let g := fun S : Sites => (quadrant w.length v h S).count z
  have pay : f (i,j) = g (T.filter (Corners.rim w)) + g (T.filter (spare T P)) +
      g (P.filter (unused T)) + g (F.filter (loose T)) + g (F.filter (loose T)) := by
    simp only [f,payment,g,z,quadrant,band,remaining,List.filter_append,List.count_append]
  have pos {S : Sites} (mem : z ∈ S) : 1 ≤ g S :=
    List.count_pos_iff.mpr (near big v h il ih jl jh mem)
  have side (r : decide (i=1 ∨ j=1) = true) (t : z ∈ T) :
      1 ≤ g (T.filter (Corners.rim w)) := by
    apply pos
    refine List.mem_filter.mpr ⟨t,(Corners.rim_iff _ _).mpr ?_⟩
    rcases of_decide_eq_true r with rfl|rfl
    · cases v <;> simp [z,cell,Border,yAt] <;> omega
    · cases h <;> simp [z,cell,Border,xAt] <;> omega
  apply arithmetic _ (A i j) _ _ _ _ (f (i,j)) _ _ vr hr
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
  · intro t which
    have tree := eq.mp t
    have sp : spare T P z = true := by
      have a := covered L tree
      have b := coverVer L tree
      simp only [spare,decide_eq_true_eq]
      omega
    have extra := pos (S:=T.filter (spare T P)) (List.mem_filter.mpr ⟨tree,sp⟩)
    exact ⟨by omega,fun r => by have := side r tree; omega⟩

private theorem sixCredit (f : Point → Nat) (ps : List Point) :
    (SixWindow.four (flag f 1) (flag f 2) ps → 4 ≤ (ps.map f).sum) ∧
    (five (flag f 1) (flag f 2) ps → 5 ≤ (ps.map f).sum) ∧
    (six (flag f 1) (flag f 2) ps → 6 ≤ (ps.map f).sum) := by
  induction ps with
  | nil => simp [SixWindow.four,five,six]
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [SixWindow.four,five,six,List.map_cons,List.sum_cons]
    have a : flag f 1 i j = true → 1 ≤ f (i,j) := of_decide_eq_true
    have b : flag f 2 i j = true → 2 ≤ f (i,j) := of_decide_eq_true
    have low := credit f ps
    constructor
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (low.2.1 u)
      · exact Nat.add_le_add (a h) (low.2.2 u)
      · exact Nat.le_trans (ih.1 h) (Nat.le_add_left _ _)
    constructor
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (low.2.2 u)
      · exact Nat.add_le_add (a h) (ih.1 u)
      · exact Nat.le_trans (ih.2.1 h) (Nat.le_add_left _ _)
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (ih.1 u)
      · exact Nat.add_le_add (a h) (ih.2.1 u)
      · exact Nat.le_trans (ih.2.2 h) (Nat.le_add_left _ _)

private def Both (w : Board) (T : Sites) : Prop :=
  ∀ v h : Bool, side (mark w.length T v h) ∧ side (fun i j => mark w.length T v h j i)

private theorem cornerAux (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (fork : Both w T) (v h : Bool) :
    6 ≤ (cells.map (payment w T P F v h)).sum := by
  let f := payment w T P F v h
  let A := mark w.length T v h
  have all (p : Nat → Prop) (a : ∀ i, 0 < i → i ≤ 8 → p i) : eight p :=
    ⟨⟨a 1 (by decide) (by decide),a 2 (by decide) (by decide),
      a 3 (by decide) (by decide),a 4 (by decide) (by decide),
      a 5 (by decide) (by decide),a 6 (by decide) (by decide),
      a 7 (by decide) (by decide)⟩,a 8 (by decide) (by decide)⟩
  have ok : claim A (flag f 1) (flag f 2) := by
    refine ⟨?_,all _ ?_,all _ ?_,fork v h⟩
    · exact (CornerGrid.localRules L (by omega) (by omega) v h).1
    · intro i _ _
      simp [A,mark]
    · intro i il ih
      apply all
      intro j jl jh
      exact ⟨noBlock L.core (by omega) v h il (by omega) jl (by omega),
        localFee L big many v h il ih jl jh⟩
  exact (sixCredit _ _).2.2 (result _ _ _ ok)

/-- Every endpoint of a horizontal component of a row is paid.
Both endpoints might also be vertical endpoints. We need only one
unit per cell for this assertion. -/
theorem edgeFee (L : Incidence.Layout w T P F) {z : Cell 18} (hz : z ∈ T)
    (single : TightCap.hor T z = 1) : z ∈ remaining w T P F := by
  have e := TightCap.add T z
  have b := coverVer L hz (by omega)
  have sp : spare T P z = true := decide_eq_true (by omega)
  simp only [remaining,List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_filter.mpr ⟨hz,sp⟩))))

/-- Single releases along the two directions at a corner supply all
the hypotheses of the six-unit window. -/
theorem cornerCost (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (v s : Bool) :
    6 ≤ (cells.map (payment w T P F v s)).sum := by
  refine cornerAux L big many ?_ v s
  intro a b
  have all (x : Bits) (ok : ∀ j, 1 ≤ j → j ≤ 5 → ForkWindow.prohibit x j) : side x :=
    ⟨ok 1 (by decide) (by decide),ok 2 (by decide) (by decide),
     ok 3 (by decide) (by decide),ok 4 (by decide) (by decide),ok 5 (by decide) (by decide)⟩
  exact ⟨all _ (ForkRelease.forbid L h many big a b),all _ (SideFork.forbid L h many big a b)⟩

private theorem lrSum (m : Nat) (v : Bool) (S : Sites) :
    (quadrant m v false S).length + (quadrant m v true S).length ≤
      (band m 8 v S).length := by
  have split (A : Sites) :
      (A.filter fun x => decide (x.2.val < 8)).length +
      (A.filter fun x => decide (10 ≤ x.2.val)).length ≤ A.length := by
    induction A with
    | nil => simp
    | cons x A ih =>
      simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
  exact split _

theorem endLower (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (v : Bool) :
    12 ≤ (band w.length 8 v (remaining w T P F)).length := by
  have c (s : Bool) := Nat.le_trans (cornerCost L h big many v s) (limited w T P F big v s)
  exact Nat.le_trans (Nat.add_le_add (c false) (c true)) (lrSum _ _ _)

theorem splitRows (m : Nat) (big : 23 ≤ m) (S : Sites) :
    (band m 8 false S).length + (band m 8 true S).length +
      (S.filter (fun z => decide (8 ≤ z.1 ∧ z.1 + 8 < m))).length = S.length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [band,List.filter_cons,decide_eq_true_eq,if_true,if_false,
      Bool.false_eq_true,List.length_cons] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- After the four disjoint corner boxes, at most one unit remains
in all the intervening rows together. -/
theorem middle (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 23) :
    ((remaining w T P F).filter (fun z => decide (8 ≤ z.1 ∧ z.1 + 8 < w.length))).length ≤ 1 := by
  have a := endLower L h big many false
  have b := endLower L h big many true
  have c := budget L
  have d := splitRows _ big (remaining w T P F)
  omega

private theorem disjoint (m : Nat) (big : 23 ≤ m) (v : Bool) (S : Sites) :
    (band m 11 v S).length + (band m 8 (!v) S).length ≤ S.length := by
  induction S with
  | nil => simp [band]
  | cons x S ih =>
    cases v <;> simp only [band,List.filter_cons,decide_eq_true_eq,if_true,if_false,
      Bool.false_eq_true,Bool.not_true,Bool.not_false,List.length_cons] at ih ⊢ <;>
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- The opposite end consumes at least twelve of the twenty-five
available units. The inward eleven rows therefore use at most thirteen. -/
theorem endUpper (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 23) (v : Bool) :
    (band w.length 11 v (remaining w T P F)).length ≤ 13 := by
  have a := endLower L h big many (!v)
  have c := budget L
  have d := disjoint _ big v (remaining w T P F)
  omega

end Strip.EndLedger
