import Strip.EndBudget
import Strip.StandardRun

/-!
# Excluding the largest of the six candidate weights at width eighteen

A budget of fourteen forces a standard cut and hence six disjoint
vertical runs. Every vertical run has two endpoints. Counting degrees
in the tree charges these endpoints to right angles, apart from two
units. Equality forces every horizontal leaf to be absent and forbids
a branch from the interior of a vertical run. Together with the four
corner contacts this contradicts connectedness.
-/
namespace Strip.TightCap
open Grid Prune Cells RowLedger CornerGrid TreeCount Angles BandBudget
set_option maxHeartbeats 2400000

variable {w : Board} {T P F : Sites} {x : Cell 18}

def updn (x y : Cell 18) : Bool :=
  decide (y.2 = x.2 ∧ (y.1+1 = x.1 ∨ x.1+1 = y.1))
def lr (x y : Cell 18) : Bool :=
  decide (y.1 = x.1 ∧ (y.2.val+1 = x.2.val ∨ x.2.val+1 = y.2.val))

def ver (T : Sites) (x : Cell 18) := (T.filter (updn x)).length
def hor (T : Sites) (x : Cell 18) := (T.filter (lr x)).length
def endpt (T : Sites) (x : Cell 18) := decide (ver T x = 1)
def turn (T P : Sites) (x : Cell 18) :=
  (P.filter fun z => decide (x ∈ bends T z)).length

theorem add (T : Sites) (x : Cell 18) :
    degree T x = ver T x + hor T x := by
  induction T with
  | nil => simp [degree,hor,ver]
  | cons y T ih =>
    have a : adjacent x y = true ↔ updn x y = true ∨ lr x y = true := by
      simp only [adjacent_iff,Touch,Forward,updn,lr,decide_eq_true_eq,Fin.ext_iff]
      omega
    have b : updn x y = true → lr x y = false := by
      simp only [updn,lr,decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    unfold degree hor ver at *
    cases u : updn x y <;> cases l : lr x y <;> cases e : adjacent x y <;>
      simp [u,l,e,List.filter] at * <;> omega

theorem horizontal (L : Incidence.Layout w T P F) (x : Cell 18) :
    hor T x ≤ 2 := by
  let a : Fin 18 := ⟨x.2.val-1,by omega⟩
  let b : Fin 18 := ⟨min 17 (x.2.val+1),by omega⟩
  apply Degree.card_le (t:=[(x.1,a),(x.1,b)]) (Cells.filtered _ _ L.core.nd)
  intro y hy
  have h := (of_decide_eq_true (List.mem_filter.mp hy).2)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases h.2 with e|e
  · exact .inl (Prod.ext h.1 (Fin.ext (by simp only [a]; omega)))
  · exact .inr (Prod.ext h.1 (Fin.ext (by simp only [b]; omega)))

theorem covered (L : Incidence.Layout w T P F) (hx : x ∈ T)
    (pos : 0 < ver T x) : hor T x ≤ turn T P x := by
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨tv,e⟩ := List.mem_filter.mp hv
  obtain ⟨eq,near⟩ := of_decide_eq_true e
  let pins := P.filter fun z => decide (x ∈ bends T z)
  have cmp : hor T x ≤ (pins.map (fun z => colArm z x)).length := by
    apply Degree.card_le (Cells.filtered _ _ L.core.nd)
    intro u hu
    obtain ⟨tu,ee⟩ := List.mem_filter.mp hu
    obtain ⟨same,step⟩ := of_decide_eq_true ee
    have b := fromArms hx tu tv same eq step.symm near.symm
    have pin := (L.marks _).mpr (opposite L.core b)
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨pin,decide_eq_true b⟩,Prod.ext same.symm rfl⟩
  rwa [List.length_map] at cmp

/-- Transposed angle count when a horizontal neighbour is given. -/
theorem coverVer (L : Incidence.Layout w T P F) (hx : x ∈ T)
    (pos : 0 < hor T x) : ver T x ≤ turn T P x := by
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨tv,e⟩ := List.mem_filter.mp hv
  obtain ⟨eq,near⟩ := of_decide_eq_true e
  let pins := P.filter fun z => decide (x ∈ bends T z)
  have cmp : ver T x ≤ (pins.map (fun z => rowArm z x)).length := by
    apply Degree.card_le (Cells.filtered _ _ L.core.nd)
    intro u hu
    obtain ⟨tu,ee⟩ := List.mem_filter.mp hu
    obtain ⟨same,step⟩ := of_decide_eq_true ee
    have b := fromArms hx tv tu eq same near.symm step.symm
    have pin := (L.marks _).mpr (opposite L.core b)
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨pin,decide_eq_true b⟩,Prod.ext rfl same.symm⟩
  rwa [List.length_map] at cmp

theorem localBound (L : Incidence.Layout w T P F) (hx : x ∈ T) :
    degree T x + (endpt T x).toNat ≤ 2 + turn T P x := by
  have a := add T x
  have b := horizontal L x
  have c := covered L hx
  have d : ver T x ≤ 2 := by
    apply Degree.card_le (t:=[(x.1-1,x.2),(x.1+1,x.2)]) (Cells.filtered _ _ L.core.nd)
    intro y hy
    have h := of_decide_eq_true (List.mem_filter.mp hy).2
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact h.2.elim (fun _ => .inl (Prod.ext (by omega) h.1))
      (fun e => .inr (Prod.ext e.symm h.1))
  by_cases u : ver T x = 1
  · simp only [endpt,u,decide_true,Bool.toNat_true]; omega
  · simp only [endpt,decide_eq_false u,Bool.toNat_false]; omega

private theorem sumBound (L : Incidence.Layout w T P F) (S : Sites)
    (sub : ∀ z ∈ S, z ∈ T) :
    (S.map (degree T)).sum + (S.filter (endpt T)).length ≤
      2*S.length + (S.map (turn T P)).sum ∧
    ((S.map (degree T)).sum + (S.filter (endpt T)).length =
      2*S.length + (S.map (turn T P)).sum → ∀ z ∈ S,
        degree T z + (endpt T z).toNat = 2 + turn T P z) := by
  induction S with
  | nil => simp
  | cons z S ih =>
    obtain ⟨a,b⟩ := ih (fun x h => sub x (List.mem_cons.mpr (.inr h)))
    have e := localBound L (sub z (by simp))
    have len : ((z::S).filter (endpt T)).length =
        (endpt T z).toNat + (S.filter (endpt T)).length := by
      cases h : endpt T z <;> simp [List.filter,h,Nat.add_comm]
    simp only [len,List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨by omega,?_⟩
    intro s x h
    rcases List.mem_cons.mp h with rfl|hx
    · omega
    · exact b (by omega) _ hx

theorem swapSum (T P S : Sites) :
    (S.map (turn T P)).sum =
      (P.map fun z => (S.filter (fun x => decide (x ∈ bends T z))).length).sum := by
  induction S with
  | nil =>
    induction P with
    | nil => rfl
    | cons z P ih => simpa using ih
  | cons x S ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction P with
    | nil => simp [turn]
    | cons z P ih =>
      simp only [turn,List.map_cons,List.sum_cons] at ih ⊢
      cases e : decide (x ∈ bends T z) <;>
        simp only [List.filter_cons,e,Bool.false_eq_true,if_true,if_false,List.length_cons] at ih ⊢ <;> omega

theorem turns (L : Incidence.Layout w T P F) :
    (T.map (turn T P)).sum ≤ Incidence.duplicate T P := by
  rw [swapSum T P T]
  have each (z : Cell 18) (hz : z ∈ P) :
      (T.filter (fun x => decide (x ∈ bends T z))).length ≤ degree T z - 1 := by
    have a := Angles.pin L.core ((L.marks _).mp hz)
    have b : (T.filter (fun x => decide (x ∈ bends T z))).length ≤ (bends T z).length :=
      Degree.card_le (Cells.filtered _ _ L.core.nd)
        (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    omega
  unfold Incidence.duplicate
  clear L
  induction P with
  | nil => exact Nat.le_refl _
  | cons z P ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (each z (by simp)) (ih fun _ h => each _ (List.mem_cons.mpr (.inr h)))

private theorem run (L : Incidence.Layout w T P F) (high : 23 ≤ w.length)
    (many : 72 < countWord w) (cheap : total w T ≤ 14) :
    ∃ y, StandardRun.Run w T y 6 := by
  obtain ⟨a,ia,top⟩ := EndBudget.choose L (by omega) many false
  obtain ⟨b,ib,bot⟩ := EndBudget.choose L (by omega) many true
  change 6 + a/8 ≤ tally (row w T) 0 a at top
  change 6 + b/8 ≤ tally (row w T) (w.length-b) b at bot
  have eq : total w T = tally (row w T) 0 w.length := by simp [total,tally]
  rw [show tally (row w T) 0 w.length =
        tally (row w T) 0 (a+(w.length-a-b)+b) from congrArg _ (by omega),
      EndBudget.add,EndBudget.add,show 0+(a+(w.length-a-b)) = w.length-b by omega,
      Nat.zero_add] at eq
  have count (n t : Nat) (h : 6*tally (row w T) t n + 6 ≤ n) :
      hasRun (row w T) t n 6 := by
    induction n using Nat.strongRecOn generalizing t with
    | ind n ih =>
      rcases first (row w T) t n with clean|⟨j,jl,pos,clean⟩
      · exact ⟨t,by omega,by omega,fun i _ => clean i (by omega)⟩
      by_cases six : 6 ≤ j
      · exact ⟨t,by omega,by omega,fun i _ => clean i (by omega)⟩
      let r := n-j-1
      have bound : n = j+1+r := by unfold r; omega
      have sum : tally (row w T) t n = row w T (t+j) + tally (row w T) (t+j+1) r := by
        rw [bound,BandBudget.split clean]
      obtain ⟨y,lo,hi,good⟩ := ih r (by omega) (t+j+1) (by omega)
      exact ⟨y,by omega,by omega,good⟩
  obtain ⟨y,_,hi,good⟩ := count (w.length-a-b) a (by rcases ia with rfl|rfl <;>
    rcases ib with rfl|rfl <;> omega)
  refine ⟨y,by omega,?_⟩
  intro s lo hi
  have z := good (s-y) (by omega)
  rwa [Nat.add_sub_of_le lo] at z

def points (T : Sites) := T.filter (endpt T)
def upTag (T : Sites) (x : Cell 18) := decide ((x.1+1,x.2) ∈ T)

private theorem point {t : Nat} {i : Fin 18} (L : Incidence.Layout w T P F)
    (hx : (t,i) ∈ T) (up : ((t+1,i) ∈ T ∧ ∀ r, r+1=t → (r,i) ∉ T) ∨
      ((t+1,i) ∉ T ∧ ∃ r, r+1=t ∧ (r,i) ∈ T)) : (t,i) ∈ points T := by
  refine List.mem_filter.mpr ⟨hx,decide_eq_true ?_⟩
  have single : ∃ v, v ∈ T ∧ updn (t,i) v = true ∧
      ∀ u ∈ T, updn (t,i) u = true → u = v := by
    rcases up with ⟨h,a⟩|⟨h,r,e,b⟩
    · refine ⟨(t+1,i),h,by simp [updn],?_⟩
      rintro ⟨s,j⟩ mem same
      simp only [updn,decide_eq_true_eq] at same
      rcases same with ⟨rfl,lt|lt⟩
      · exact False.elim (a s lt mem)
      · rw [lt]
    · refine ⟨(r,i),b,by simp [updn,e],?_⟩
      rintro ⟨s,j⟩ mem same
      simp only [updn,decide_eq_true_eq] at same
      rcases same with ⟨rfl,lt|lt⟩
      · rw [show s=r by omega]
      · exact False.elim (h (lt.symm ▸ mem))
  obtain ⟨v,mem,step,only⟩ := single
  have bound : ver T (t,i) ≤ 1 := by
    apply Degree.card_le (t:=[v]) (Cells.filtered _ _ L.core.nd)
    intro z h
    exact List.mem_singleton.mpr (only _ (List.mem_filter.mp h).1 (List.mem_filter.mp h).2)
  have pos : 0 < ver T (t,i) := List.length_pos_iff_exists_mem.mpr
    ⟨v,List.mem_filter.mpr ⟨mem,step⟩⟩
  omega

theorem extremities (L : Incidence.Layout w T P F)
    {i : Fin 18} {t : Nat} (a : (t,i) ∈ T) (b : (t+1,i) ∈ T) :
    (∃ x ∈ points T, x.2 = i ∧ upTag T x = true ∧ x.1 ≤ t) ∧
    (∃ x ∈ points T, x.2 = i ∧ upTag T x = false ∧ t < x.1) := by
  constructor
  · induction t with
    | zero =>
      exact ⟨_,point L a (.inl ⟨b,fun _ h => by omega⟩),rfl,decide_eq_true b,by simp⟩
    | succ t ih =>
      by_cases prev : (t,i) ∈ T
      · obtain ⟨x,m,e,d,z⟩ := ih prev a
        exact ⟨x,m,e,d,by omega⟩
      · refine ⟨_,point L a (.inl ⟨b,?_⟩),rfl,decide_eq_true b,Nat.le_refl _⟩
        intro r eq
        rwa [show r=t by omega]
  · induction d : w.length-t using Nat.strongRecOn generalizing t with
    | ind d ih =>
      obtain ⟨row,e⟩ := (L.core.sub _ b).1
      have ht : t+1 < w.length := (List.getElem?_eq_some_iff.mp e).choose
      by_cases more : (t+1+1,i) ∈ T
      · obtain ⟨x,m,e,d,z⟩ := ih (w.length-(t+1)) (by omega) b more rfl
        exact ⟨x,m,e,d,by omega⟩
      · exact ⟨_,point L b (.inr ⟨more,t,rfl,a⟩),rfl,decide_eq_false more,Nat.lt_succ_self _⟩

def tag (T : Sites) (x : Cell 18) := (x.2.val,upTag T x)
def target (j : Fin 12) := (3*(j.val/2)+1,decide (j.val%2=0))

private theorem representatives (L : Incidence.Layout w T P F)
    (high : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 14) :
    ∃ S : Sites, S.Nodup ∧ S.length = 12 ∧ (∀ x ∈ S, x ∈ points T ∧ x.2.val%3=1) ∧
      ∀ x ∈ S, ∀ y ∈ S, tag T x = tag T y → x = y := by
  obtain ⟨t,h⟩ := run L high many cheap
  have std (u : Nat) (l : t < u) (a : u+1 < t+6) (i : Fin 18) (mod : i.val%3=1) :
      (u,i) ∈ T := by
    rw [← present L.core.nd, StandardRun.run18 L many h (by decide) u l a _ (by omega) (by omega),
      if_pos (by omega)]
  have rep (j : Fin 12) : ∃ x ∈ points T, tag T x = target j := by
    let i : Fin 18 := ⟨3*(j.val/2)+1,by omega⟩
    have mod : i.val%3=1 := by simp only [i]; omega
    obtain ⟨⟨x,hx,cx,ax,_⟩,⟨y,hy,cy,ay,_⟩⟩ :=
      extremities L (std (t+1) (by omega) (by omega) i mod) (std (t+1+1) (by omega) (by omega) i mod)
    by_cases e : j.val%2=0
    · exact ⟨x,hx,by simp [tag,target,cx,ax,e,i]⟩
    · exact ⟨y,hy,by simp [tag,target,cy,ay,e,i]⟩
  let f := fun j => Classical.choose (rep j)
  have ok (j : Fin 12) : f j ∈ points T ∧ tag T (f j) = target j :=
    Classical.choose_spec (rep j)
  have inj : ∀ i j : Fin 12, target i = target j → i=j := by decide
  refine ⟨(List.finRange 12).map f,?_,by simp,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [List.getElem_map,List.getElem_finRange] at eq
    have e := inj _ _ (((ok ⟨i,by simpa using hi⟩).2.symm.trans
      (congrArg (tag T) eq)).trans (ok ⟨j,by simpa using hj⟩).2)
    exact Nat.ne_of_lt lt (congrArg Fin.val e)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    have e := congrArg Prod.fst (ok j).2
    simp only [tag,target] at e
    exact ⟨(ok j).1,by omega⟩
  · intro x hx y hy same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg f (inj _ _ (((ok i).2.symm.trans same).trans (ok j).2))

private structure Rigid (w : Board) (T P F : Sites) : Prop where
  col : ∀ x ∈ points T, x.2.val%3=1
  unique : ∀ x ∈ points T, ∀ y ∈ points T, tag T x = tag T y → x = y
  equality : ∀ x ∈ T, degree T x + (endpt T x).toNat = 2 + turn T P x
  free : ∀ x ∈ F, x ∈ T
  rim : (F.filter (Corners.rim w)).length ≤ 4

private theorem rigid (L : Incidence.Layout w T P F)
    (high : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 14) :
    Rigid w T P F := by
  obtain ⟨S,nd,len,sub,inj⟩ := representatives L high many cheap
  have h := Degree.card_le nd (fun x hx => (sub x hx).1)
  have a := Corners.four L.core (by decide) (by omega) L.free
  have b := Incidence.boundary L
  have c := RowLedger.sum_eq L
  have d := turns L
  have e := TreeCount.twice L.core L.ne
  unfold edges at e
  obtain ⟨f,g⟩ := sumBound L T (fun _ z => z)
  have incl (x : Cell 18) (hx : x ∈ T) : x ∈ F := (L.free _).mpr (L.core.sub _ hx)
  have card := Degree.card_le L.core.nd incl
  unfold points at h
  have all {A B : Sites} (nA : A.Nodup) (inc : ∀ x ∈ A, x ∈ B)
      (le : B.length ≤ A.length) (x : Cell 18) (mem : x ∈ B) : x ∈ A := by
    by_cases inside : x ∈ A
    · exact inside
    have head : (x::A).Nodup := List.nodup_cons.mpr ⟨inside,nA⟩
    have cmp : (x::A).length ≤ B.length :=
      Degree.card_le head (fun y hy => (List.mem_cons.mp hy).elim (fun r => r ▸ mem) (inc y))
    simp at cmp
    omega
  have same := all nd (fun x hx => (sub x hx).1) (by unfold points; omega)
  exact ⟨fun x hx => (sub x (same x hx)).2,
    fun x hx y hy => inj x (same x hx) y (same y hy),g (by omega),
    all L.core.nd incl (by omega),by omega⟩

/-- If a side column occurred, its extreme horizontal capacity would
force a vertical run in a column outside the six standard centres. -/
private theorem avoids (L : Incidence.Layout w T P F) (R : Rigid w T P F)
    (x : Cell 18) (hx : x ∈ T) : x.2.val ≠ 0 ∧ x.2.val ≠ 17 := by
  apply Classical.byContradiction
  intro side
  have one : hor T x ≤ 1 := by
    let j : Fin 18 := ⟨if x.2.val=0 then 1 else 16, by split <;> decide⟩
    apply Degree.card_le (t:=[(x.1,j)]) (Cells.filtered _ _ L.core.nd)
    intro y hy
    have h := of_decide_eq_true (List.mem_filter.mp hy).2
    exact List.mem_singleton.mpr (Prod.ext h.1 (Fin.ext (by simp only [j]; split <;> omega)))
  have a := R.equality x hx
  have b := add T x
  have pos : 0 < ver T x := by
    by_cases z : ver T x=0
    · simp [endpt,z] at a
      omega
    · omega
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨tv,e⟩ := List.mem_filter.mp hv
  obtain ⟨eq,near⟩ := of_decide_eq_true e
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := v
  simp only at eq near
  subst j
  have existsPt : ∃ z ∈ points T, z.2 = i := by
    rcases near with e|e
    · subst x
      obtain ⟨z,hz,iz,_⟩ := (extremities L tv hx).1
      exact ⟨z,hz,iz⟩
    · subst y
      obtain ⟨z,hz,iz,_⟩ := (extremities L hx tv).1
      exact ⟨z,hz,iz⟩
  obtain ⟨z,hz,iz⟩ := existsPt
  have bad := R.col z hz
  rw [iz] at bad
  simp only at side
  omega

private theorem corner (L : Incidence.Layout w T P F) (R : Rigid w T P F)
    (t : Nat) (valid : t < w.length) (i : Fin 18) (side : i.val = 0 ∨ i.val = 17) :
    ∃ j : Fin 18, (t,j) ∈ T ∧ (j.val+1=i.val ∨ i.val+1=j.val) := by
  have pin : Marked w (t,i) := by
    apply Classical.byContradiction
    intro no
    have free : Free w (t,i) := ⟨⟨_,List.getElem?_eq_getElem valid⟩,no⟩
    have bad := avoids L R _ (R.free _ ((L.free _).mpr free))
    simp only at bad
    omega
  obtain ⟨⟨s,j⟩,h,step⟩ := L.core.dominates _ pin
  have off := avoids L R _ h
  simp only [Touch,Forward,Fin.ext_iff] at step off
  have eq : t=s := by omega
  subst s
  exact ⟨j,h,by omega⟩

private theorem one (L : Incidence.Layout w T P F) (R : Rigid w T P F)
    {t : Nat} : hor T (t,1) ≤ 1 := by
  apply Degree.card_le (t:=[(t,2)]) (Cells.filtered _ _ L.core.nd)
  intro y hy
  have h := of_decide_eq_true (List.mem_filter.mp hy).2
  have off := avoids L R _ (List.mem_filter.mp hy).1
  exact List.mem_singleton.mpr (Prod.ext h.1 (Fin.ext (by
    have step : y.2.val+1=1 ∨ 1+1=y.2.val := h.2
    change y.2.val=2
    omega)))

private theorem second (L : Incidence.Layout w T P F) (R : Rigid w T P F)
    {t : Nat} (hx : (t,1) ∈ T) {v : Cell 18} (hv : v ∈ T) (across : v.1=t)
    (adj : v.2.val=2) : (t,1) ∈ points T := by
  have cmp : ver T (t,1) ≤ turn T P (t,1) := by
    let pins := P.filter fun z => decide ((t,1) ∈ bends T z)
    have cmp : ver T (t,1) ≤ (pins.map (fun z => rowArm z (t,1))).length := by
      apply Degree.card_le (Cells.filtered _ _ L.core.nd)
      intro u hu
      obtain ⟨tu,ee⟩ := List.mem_filter.mp hu
      obtain ⟨same,step⟩ := of_decide_eq_true ee
      have b := fromArms hx hv tu across same (.inl adj.symm) step.symm
      have pin := (L.marks _).mpr (opposite L.core b)
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨pin,decide_eq_true b⟩,Prod.ext rfl same.symm⟩
    rwa [List.length_map] at cmp
  have a := R.equality _ hx
  have b := add T (t,1)
  have c := one L R (t:=t)
  refine List.mem_filter.mpr ⟨hx,decide_eq_true ?_⟩
  by_cases e : ver T (t,1)=1
  · exact e
  · simp [endpt,e] at a
    omega

private theorem impossible (L : Incidence.Layout w T P F)
    (R : Rigid w T P F) (high : 23 ≤ w.length) : False := by
  have left (t : Nat) (lt : t < w.length) : (t,1) ∈ T := by
    obtain ⟨j,h,e⟩ := corner L R t lt 0 (.inl rfl)
    have eq : j = 1 := Fin.ext (by change j.val+1=0 ∨ 0+1=j.val at e; change j.val=1; omega)
    exact eq ▸ h
  have right (t : Nat) (lt : t < w.length) : (t,16) ∈ T := by
    obtain ⟨j,h,e⟩ := corner L R t lt 17 (.inr rfl)
    have eq : j = 16 := Fin.ext (by change j.val+1=17 ∨ 17+1=j.val at e; change j.val=16; omega)
    exact eq ▸ h
  obtain ⟨⟨t,i⟩,v,tree,hv,eq,ne,step⟩ :=
    Connected.crossing L.core (fun z => z.2=1) (left 0 (by omega)) (right 0 (by omega))
      rfl (by decide)
  change i=1 at eq
  subst i
  change v.2 ≠ 1 at ne
  have e : v.1=t ∧ v.2.val=2 := by
    have avoid := avoids L R _ hv
    simp only [Touch,Forward,Fin.ext_iff] at step ne
    omega
  have pt := second L R tree hv e.1 e.2
  have top := point L (left 0 (by omega)) (.inl ⟨left 1 (by omega),fun _ h => by omega⟩)
  let d := w.length-1
  have absent : (d+1,1) ∉ T := by
    intro mem
    obtain ⟨r,a⟩ := (L.core.sub _ mem).1
    have bound : d+1 < w.length := (List.getElem?_eq_some_iff.mp a).choose
    unfold d at bound
    omega
  have last := point L (left d (by unfold d; omega))
    (.inr ⟨absent,d-1,by unfold d; omega,left _ (by unfold d; omega)⟩)
  have rim : t=0 ∨ t=d := by
    cases h : upTag T (t,1)
    · have same : tag T (t,1) = tag T (d,1) :=
        Prod.ext rfl (h.trans (decide_eq_false absent).symm)
      exact .inr (congrArg Prod.fst (R.unique _ pt _ last same))
    · have same : tag T (t,1) = tag T (0,1) :=
        Prod.ext rfl (h.trans (decide_eq_true (left 1 (by omega))).symm)
      exact .inl (congrArg Prod.fst (R.unique _ pt _ top same))
  have comp (x : Cell 18) (mem : x ∈ T) (side : x.1=0 ∨ x.1=d) :
      x ∈ F.filter (Corners.rim w) := by
    refine List.mem_filter.mpr ⟨(L.free x).mpr (L.core.sub x mem),(Corners.rim_iff _ _).mpr ?_⟩
    unfold Border
    unfold d at side
    omega
  have nd : [v,(0,1),(0,16),(d,1),(d,16)].Nodup := by
    have b : v.2 ≠ 16 := fun eq => by rw [eq] at e; omega
    have c : 0 ≠ d := by unfold d; omega
    obtain ⟨r,j⟩ := v
    simp only at ne b
    simp [ne,b,c]
  have sub : ∀ x ∈ [v,(0,1),(0,16),(d,1),(d,16)], x ∈ F.filter (Corners.rim w) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact comp _ hv (by omega)
    · exact comp _ (left 0 (by omega)) (.inl rfl)
    · exact comp _ (right 0 (by omega)) (.inl rfl)
    · exact comp _ (left d (by unfold d; omega)) (.inr rfl)
    · exact comp _ (right d (by unfold d; omega)) (.inr rfl)
  have cmp : 5 ≤ (F.filter (Corners.rim w)).length := Degree.card_le nd sub
  have bound := R.rim
  omega

/-- The tree of an alleged violation cannot have total fee fourteen
or less, irrespective of the number of prescribed colours. -/
theorem cost (L : Incidence.Layout w T P F)
    (high : 23 ≤ w.length) (many : 72 < countWord w) : 15 ≤ total w T := by
  apply Nat.le_of_not_gt
  intro cheap
  exact impossible L (rigid L high many (by omega)) high

/-- Integer rounding in the exact fee identity removes the top
candidate 12m−4 at every one of the listed test heights. -/
theorem upper (j m : Nat) (pos : 0 < j) (high : 23 ≤ m) :
    optimum 18 j m + 5 ≤ 12*m := by
  obtain ⟨w,len,h,num⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  by_cases many : 72 < countWord w
  · obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
    have a := cost L (by omega) many
    have b := RowLedger.identity L
    omega
  · omega

end Strip.TightCap
