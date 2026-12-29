import Strip.TurnFee
import Strip.CornerGrid

/-!
# Six cuts across two disjoint ends

An occupied column with no horizontal incidence in the selected ends
must turn outside them. Each such column has its own paid vertex.
For the alternative high-cost split, two units at the ends of a
horizontal run force that row to meet the selected region.
-/
namespace Strip.SixCuts

open Grid Prune Cells Strip.Core TreeCount Incidence RowLedger
  VerticalEnds AngleLower ColourRun CornerGrid

variable {w : Board} {T P F : Sites}

def bill (w : Board) (T s : Sites) := (s.map (TurnFee.sharp w T)).sum

/-- Exception indices may include more columns than the ones actually touched. -/
def Covers (T s : Sites) (bad : List (Fin 6)) : Prop :=
  ∀ i : Fin 6, ∀ x ∈ s, x ∈ T → x.2 = (triple 6 i).c → 0 < degH T x → i ∈ bad

/-- The two sides of the inequality trade an extra unit of end cost
for each tolerated exceptional column. No upper bound is needed here. -/
def Low (w : Board) (T s : Sites) : Prop :=
  ∃ bad : List (Fin 6), 12 + bad.length ≤ bill w T s ∧ Covers T s bad

theorem low_of_cases (s : Sites) (lo : 12 ≤ bill w T s)
    (cheap : bill w T s ≤ 13 → Covers T s [])
    (limited : ∃ bad, bad.length ≤ 2 ∧ Covers T s bad) : Low w T s := by
  by_cases h : bill w T s ≤ 13
  · exact ⟨[],lo,cheap h⟩
  obtain ⟨bad,small,c⟩ := limited
  exact ⟨bad,by omega,c⟩

theorem append (w : Board) (T s t : Sites) :
    bill w T (s ++ t) = bill w T s + bill w T t := by
  unfold bill
  induction s with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem pays (w : Board) (T r : Sites)
    (units : ∀ x ∈ r, 1 ≤ TurnFee.sharp w T x) : r.length ≤ bill w T r := by
  unfold bill
  induction r with
  | nil => simp
  | cons x r ih =>
    have a := units x (List.mem_cons.mpr (.inl rfl))
    have b := ih (fun y hy => units y (List.mem_cons.mpr (.inr hy)))
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Append extra paid tree vertices to the two sets already charged. -/
theorem extend (L : Layout w T P F) (s t : Sites) (nd : (s ++ t).Nodup)
    (here : ∀ z ∈ s ++ t, z.1 < w.length) (r : Sites) (nr : r.Nodup)
    (ok : ∀ x ∈ r, x ∈ T ∧ x ∉ s ++ t ∧ 1 ≤ TurnFee.sharp w T x) :
    bill w T s + bill w T t + r.length ≤ total w T + 2 := by
  have all : ((s ++ t) ++ r).Nodup := by
    refine List.nodup_append.mpr ⟨nd,nr,?_⟩
    rintro x h y hy rfl
    exact (ok _ hy).2.1 h
  have valid (z : Cell 18) (hz : z ∈ (s ++ t) ++ r) : z.1 < w.length := by
    rcases List.mem_append.mp hz with h|h
    · exact here z h
    obtain ⟨_,hr⟩ := (L.core.sub _ (ok z h).1).1
    exact (List.getElem?_eq_some_iff.mp hr).choose
  have sum : bill w T ((s ++ t) ++ r) ≤ total w T + 2 :=
    TurnFee.sharpBound L _ all valid
  rw [append,append] at sum
  have pay := pays w T r (fun x h => (ok x h).2.2)
  omega

private theorem axis {x z : Cell 18} (nd : T.Nodup) (a : x ∈ T) (b : z ∈ T)
    (e : Touch x z) :
    (z.2 = x.2 ∧ 0 < degV T z) ∨ 0 < degH T x := by
  by_cases same : z.2 = x.2
  · refine .inl ⟨same,?_⟩
    rw [degV_eq_filter]
    exact List.length_pos_iff_exists_mem.mpr ⟨x,List.mem_filter.mpr
      ⟨a,by simp only [Bool.and_eq_true,adjacent_iff,decide_eq_true_eq];
            exact ⟨Core.flip e,same⟩⟩⟩
  apply Or.inr
  obtain ⟨r,i⟩ := x
  obtain ⟨s,j⟩ := z
  simp only [Touch,Forward] at e
  dsimp only at same
  have h : s = r := by omega
  subst s
  have v := (present nd r j).mpr b
  dsimp only [degH]
  rcases (show j.val+1 = i.val ∨ j.val+1 = i.val+2 by omega) with l|u
  · rw [l] at v
    omega
  · rw [u] at v
    omega

/-- Exit a column either at the given point itself or at a vertex
having both vertical and horizontal neighbours. -/
theorem depart (K : Critical w T) {p q : Cell 18}
    (start : p ∈ T) (stop : q ∈ T) (diff : q.2 ≠ p.2) :
    ∃ x ∈ T, x.2 = p.2 ∧ 0 < degH T x ∧ (x = p ∨ 0 < degV T x) := by
  let Q := fun z : Cell 18 => z.2 = p.2 ∧ (z = p ∨ 0 < degV T z)
  obtain ⟨x,z,a,b,⟨same,up⟩,out,e⟩ :=
    Connected.crossing K Q start stop ⟨rfl,.inl rfl⟩ (fun h => diff h.1)
  rcases axis K.nd a b e with ⟨col,pos⟩ | h
  · exact False.elim (out ⟨col.trans same,.inr pos⟩)
  · exact ⟨x,a,same,h,up⟩

private theorem paid {x : Cell 18} (w : Board) (a : x ∈ T)
    (h : 0 < degH T x) (v : 0 < degV T x) : 1 ≤ TurnFee.sharp w T x := by
  rw [TurnFee.sharp,if_pos a]
  unfold surplus
  repeat' first | omega | split

private theorem unique {i j : Fin 6} (h : (triple 6 i).c = (triple 6 j).c) : i = j := by
  have e := congrArg Fin.val h
  dsimp [triple] at e
  exact Fin.ext (by omega)

theorem witness (L : Layout w T P F) {s : Sites}
    (hit : ∀ i : Fin 6, ∃ y, (y,(triple 6 i).c) ∈ T ∧ (y,(triple 6 i).c) ∈ s)
    {bad : List (Fin 6)} (cover : Covers T s bad) (i : Fin 6) (fresh : i ∉ bad) :
    ∃ x ∈ T, x.2 = (triple 6 i).c ∧ x ∉ s ∧ 1 ≤ TurnFee.sharp w T x := by
  obtain ⟨r,a,start⟩ := hit i
  let j : Fin 6 := if i = 0 then 1 else 0
  have d : j ≠ i := by unfold j; split <;> omega
  obtain ⟨u,b,_⟩ := hit j
  obtain ⟨x,t,c,h,v⟩ := depart L.core a b (fun e => d (unique e))
  have away : x ∉ s := fun inside => fresh (cover i x inside t c h)
  refine ⟨x,t,c,away,paid w t h ?_⟩
  exact v.resolve_left (fun eq => away (eq.symm ▸ start))

private theorem collect (L : Layout w T P F) {s : Sites}
    (hit : ∀ i : Fin 6, ∃ y, (y,(triple 6 i).c) ∈ T ∧ (y,(triple 6 i).c) ∈ s)
    {bad : List (Fin 6)} (cover : Covers T s bad)
    (indices : List (Fin 6)) (nd : indices.Nodup) (fresh : ∀ i ∈ indices, i ∉ bad) :
    ∃ r : Sites, r.Nodup ∧ r.length = indices.length ∧
      ∀ x ∈ r, x ∈ T ∧ x ∉ s ∧ 1 ≤ TurnFee.sharp w T x ∧
        ∃ i ∈ indices, x.2 = (triple 6 i).c := by
  induction indices with
  | nil => exact ⟨[],by simp⟩
  | cons i indices ih =>
    obtain ⟨free,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨x,t,c,away,pay⟩ := witness L hit cover i (fresh i (by simp))
    obtain ⟨r,nr,len,ok⟩ := ih tail (fun j h => fresh j (List.mem_cons.mpr (.inr h)))
    have new : x ∉ r := by
      intro hy
      obtain ⟨j,mem,same⟩ := (ok _ hy).2.2.2
      exact free (unique (same.symm.trans c) ▸ mem)
    refine ⟨x::r,List.nodup_cons.mpr ⟨new,nr⟩,by simp [len],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|later
    · exact ⟨t,away,pay,i,by simp,c⟩
    · obtain ⟨u,h,z,j,mem,same⟩ := ok _ later
      exact ⟨u,h,z,j,List.mem_cons.mpr (.inr mem),same⟩

/-- Every exceptional index can consume at most one of the six payments. -/
theorem six (L : Layout w T P F) (s t : Sites) (nd : (s ++ t).Nodup)
    (here : ∀ z ∈ s ++ t, z.1 < w.length)
    (hit : ∀ i : Fin 6, ∃ y, (y,(triple 6 i).c) ∈ T ∧ (y,(triple 6 i).c) ∈ s ++ t)
    {bad : List (Fin 6)} (cover : Covers T (s ++ t) bad) :
    6 + bill w T s + bill w T t ≤ total w T + 2 + bad.length := by
  let all := List.finRange 6
  let test := fun i : Fin 6 => decide (i ∈ bad)
  have ndAll : all.Nodup := by decide +kernel
  have few : (all.filter test).length ≤ bad.length := by
    apply Degree.card_le (filtered _ _ ndAll)
    intro i h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have split := partition_length test all
  have len : all.length = 6 := List.length_finRange
  obtain ⟨r,nr,eq,ok⟩ := collect L hit cover (all.filter fun i => !test i)
    (filtered _ _ ndAll) (by intro i h; simpa [test] using (List.mem_filter.mp h).2)
  have extra := extend L s t nd here r nr (fun x h =>
    ⟨(ok x h).1,(ok x h).2.1,(ok x h).2.2.1⟩)
  omega

theorem closeA (L : Layout w T P F) (s t : Sites) (nd : (s ++ t).Nodup)
    (here : ∀ z ∈ s ++ t, z.1 < w.length)
    (hit : ∀ i : Fin 6, ∃ y, (y,(triple 6 i).c) ∈ T ∧ (y,(triple 6 i).c) ∈ s ++ t)
    (left : Low w T s) (right : Low w T t) : 29 ≤ total w T := by
  obtain ⟨a,lo,u⟩ := left
  obtain ⟨b,hi,v⟩ := right
  have both : Covers T (s ++ t) (a ++ b) := by
    intro i x mem h c d
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp
      (fun p => u i x p h c d) (fun p => v i x p h c d))
  have h := six L s t nd here hit both
  rw [List.length_append] at h
  have id := RowLedger.identity L
  omega

/-- Follow a horizontal run to the left until the first missing bit. -/
private theorem leftEnd (nd : T.Nodup) {y : Nat} {i j : Fin 18}
    (adj : i.val+1 = j.val) (first : (y,i) ∈ T) (second : (y,j) ∈ T) :
    ∃ l : Fin 18, l.val ≤ i.val ∧ (y,l) ∈ T ∧ degH T (y,l) = 1 := by
  generalize e : i.val = d
  induction d using Nat.strongRecOn generalizing i j with
  | ind d ih =>
    by_cases pos : 0 < X T y i.val
    · obtain ⟨k,eq,hk⟩ := (seen _ _ _).mp pos
      obtain ⟨l,lt,h,p⟩ := ih k.val (by omega) eq hk first rfl
      exact ⟨l,by omega,h,p⟩
    · refine ⟨i,by omega,first,?_⟩
      dsimp only [degH]
      rw [show X T y i.val = 0 by omega, show i.val+2=j.val+1 by omega,
        (present nd y j).mpr second]

private theorem rightEnd (nd : T.Nodup) {y : Nat} {i j : Fin 18}
    (adj : i.val+1 = j.val) (first : (y,i) ∈ T) (second : (y,j) ∈ T) :
    ∃ r : Fin 18, j.val ≤ r.val ∧ (y,r) ∈ T ∧ degH T (y,r) = 1 := by
  generalize e : 18-j.val = d
  induction d using Nat.strongRecOn generalizing i j with
  | ind d ih =>
    by_cases pos : 0 < X T y (j.val+2)
    · obtain ⟨k,eq,hk⟩ := (seen _ _ _).mp pos
      obtain ⟨r,lt,h,p⟩ := ih (18-k.val) (by omega) (i := j) (j := k) (by omega) second hk rfl
      exact ⟨r,by omega,h,p⟩
    · refine ⟨j,Nat.le_refl _,second,?_⟩
      dsimp only [degH]
      rw [show X T y (j.val+2) = 0 by omega,← adj,(present nd y i).mpr first]

theorem twoInRow (L : Layout w T P F) {y : Nat} {i j : Fin 18}
    (adj : i.val+1 = j.val) (first : (y,i) ∈ T) (second : (y,j) ∈ T) :
    ∃ a b : Fin 18, a ≠ b ∧ (y,a) ∈ T ∧ (y,b) ∈ T ∧
      1 ≤ TurnFee.sharp w T (y,a) ∧ 1 ≤ TurnFee.sharp w T (y,b) := by
  obtain ⟨a,l,u,ea⟩ := leftEnd L.core.nd adj first second
  obtain ⟨b,r,v,eb⟩ := rightEnd L.core.nd adj first second
  have pay (x : Cell 18) (t : x ∈ T) (h : degH T x = 1) : 1 ≤ TurnFee.sharp w T x := by
    apply Nat.le_trans _ (TurnFee.le_sharp L.core.nd w x)
    rw [TurnFee.fee,if_pos t,if_pos (.inr h)]
    omega
  exact ⟨a,b,by omega,u,v,pay _ u ea,pay _ v eb⟩

/-- With only one unit left outside the two ends there can be no
horizontal tree edge on a row disjoint from them. -/
theorem intersects (L : Layout w T P F) (s t : Sites) (nd : (s ++ t).Nodup)
    (here : ∀ z ∈ s ++ t, z.1 < w.length)
    (spent : 27 ≤ bill w T s + bill w T t) (low : total w T ≤ 26)
    {y : Nat} {i j : Fin 18} (adj : i.val+1 = j.val)
    (first : (y,i) ∈ T) (second : (y,j) ∈ T) :
    ∃ z ∈ s ++ t, z.1 = y := by
  obtain ⟨a,b,ne,u,v,payA,payB⟩ := twoInRow L adj first second
  apply Classical.byContradiction
  intro no
  have extra := extend L s t nd here [(y,a),(y,b)] (by simp [ne]) (by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨u,fun h => no ⟨_,h,rfl⟩,payA⟩
    · exact ⟨v,fun h => no ⟨_,h,rfl⟩,payB⟩)
  simp only [List.length_cons,List.length_nil] at extra
  omega

end Strip.SixCuts
