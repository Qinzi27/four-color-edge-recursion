import Strip.AngleLower

/-!
# A local account of the tree identity and the unused pin contacts

Each vertex with a unique neighbour in one of the two directions
contributes a unit. A pin with two opposite contacts but no perpendicular
contact has no bend and contributes a separate unit. Outside the tree,
a free site contributes two. All these charges can be used on any
duplicate-free subset of the board.
-/

namespace Strip.TurnFee

open Grid Prune Cells Strip.Core TreeCount Corners Incidence RowLedger
  VerticalEnds AngleLower

variable {n : Nat} {w : List (Pins n)} {T P F : List (Cell n)} {x : Cell n}

def fee (w : List (Pins n)) (T : List (Cell n)) (x : Cell n) : Nat :=
  if x ∈ T then
    (rim w x).toNat + (if degV T x = 1 ∨ degH T x = 1 then 1 else 0)
  else if degV T x = 0 ∧ degH T x = 0 then 2
  else if (degV T x = 2 ∧ degH T x = 0) ∨ (degV T x = 0 ∧ degH T x = 2) then 1
  else 0

/-- The untruncated version retains the second unit at a vertex with
four neighbours and all unused pin contacts. -/
def sharp (w : List (Pins n)) (T : List (Cell n)) (x : Cell n) : Nat :=
  if x ∈ T then (rim w x).toNat + (if degV T x = 1 then 1 else 0) + surplus T x
  else if degree T x = 0 then 2 else Angles.extra T x

theorem degreeEq (T : List (Cell n)) (x : Cell n) :
    degree T x = degV T x + degH T x := by
  obtain ⟨r,i⟩ := x
  rw [RowLedger.four]
  dsimp only [degV,degH]
  omega

/-- An angle opposite x requires neighbours of x in both directions. -/
theorem crossed (nd : T.Nodup) (pos : 0 < (Angles.bends T x).length) :
    0 < degV T x ∧ 0 < degH T x := by
  obtain ⟨r,i⟩ := x
  obtain ⟨⟨s,j⟩,h⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨_,vert,horiz,a,b⟩ := Angles.mem_bends.mp h
  dsimp only [Angles.rowArm,Angles.colArm] at vert horiz a b
  dsimp only [degV,degH]
  constructor
  · have hit := (present nd s i).mpr b
    rcases vert with e|e
    · rw [if_neg (by omega : r ≠ 0), show r-1=s by omega]
      omega
    · rw [e]
      omega
  · have hit := (present nd r j).mpr a
    rcases horiz with e|e
    · rw [← e]
      omega
    · rw [show i.val+2=j.val+1 by omega]
      omega

theorem le_sharp (nd : T.Nodup) (w : List (Pins n)) (x : Cell n) :
    fee w T x ≤ sharp w T x := by
  by_cases t : x ∈ T
  · rw [fee,sharp,if_pos t,if_pos t]
    unfold surplus
    repeat' first | omega | split
  rw [fee,sharp,if_neg t,if_neg t]
  have eq := degreeEq T x
  by_cases no : degree T x = 0
  · rw [if_pos no,if_pos (by omega : degV T x = 0 ∧ degH T x = 0)]
    exact Nat.le_refl _
  rw [if_neg no,if_neg (by omega : ¬(degV T x = 0 ∧ degH T x = 0))]
  split
  · have empty : (Angles.bends T x).length = 0 := by
      by_cases pos : 0 < (Angles.bends T x).length
      · have both := crossed nd pos
        omega
      · omega
    unfold Angles.extra
    omega
  · exact Nat.zero_le _

private theorem sumErase {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat)
    {x : α} {s : List α} (mem : x ∈ s) :
    f x + ((s.erase x).map f).sum = (s.map f).sum := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases h : a = x
    · subst a
      simp
    · have rest := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      simp [h]
      omega

/-- Weighted inclusion. No order assumption on either list is used. -/
theorem select {α : Type} [BEq α] [LawfulBEq α] (f g : α → Nat)
    {s t : List α} (nd : s.Nodup) (sub : ∀ x ∈ s, x ∈ t)
    (le : ∀ x ∈ s, f x ≤ g x) : (s.map f).sum ≤ (t.map g).sum := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have here := sub x (List.mem_cons.mpr (.inl rfl))
    have keep : ∀ y ∈ s, y ∈ t.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons.mpr (.inr hy)))
    rw [List.map_cons,List.sum_cons,← sumErase g here]
    exact Nat.add_le_add (le _ (List.mem_cons.mpr (.inl rfl)))
      (ih unique keep (fun y hy => le _ (List.mem_cons.mpr (.inr hy))))

private theorem sumAppend {α : Type} (f : α → Nat) (s t : List α) :
    ((s ++ t).map f).sum = (s.map f).sum + (t.map f).sum := by
  induction s with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem treeSum (w : List (Pins n)) (s : List (Cell n))
    (sub : ∀ x ∈ s, x ∈ T) :
    (s.map (sharp w T)).sum = (s.filter (rim w)).length +
      (s.filter (fun x => decide (degV T x = 1))).length + (s.map (surplus T)).sum := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have rest := ih (fun a ha => sub a (List.mem_cons.mpr (.inr ha)))
    rw [List.map_cons,List.sum_cons,rest,sharp,if_pos (sub _ (by simp))]
    cases e : rim w x <;> by_cases h : degV T x = 1 <;>
      simp [e,h] <;> omega

private def outside (T F : List (Cell n)) :=
  F.filter (fun x => !(decide (x ∈ T)))

private theorem outsideSum (L : Layout w T P F) :
    ((outside T F).map (sharp w T)).sum ≤ 2*(F.length-T.length) := by
  have size : T.length ≤ (F.filter (fun x => decide (x ∈ T))).length := by
    apply Degree.card_le L.core.nd
    intro x t
    exact List.mem_filter.mpr ⟨(L.free x).mpr (L.core.sub _ t),decide_eq_true t⟩
  have split : (F.filter (fun x => decide (x ∈ T))).length +
      (outside T F).length = F.length := partition_length _ _
  have val : (outside T F).map (sharp w T) = (outside T F).map (fun _ => 2) := by
    apply List.map_congr_left
    intro x mem
    obtain ⟨h,b⟩ := List.mem_filter.mp mem
    have no : x ∉ T := by simpa using b
    rw [sharp,if_neg no,if_pos (unsupported L.core ((L.free x).mp h) no)]
  have two (s : List (Cell n)) : (s.map (fun _ => 2)).sum = 2*s.length := by
    induction s with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [val,two]
  omega

private theorem pinSum (L : Layout w T P F) :
    (P.map (sharp w T)).sum = (P.map (Angles.extra T)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have mark := (L.marks z).mp hz
  have no : z ∉ T := fun t => (L.core.sub _ t).2 mark
  rw [sharp,if_neg no,if_neg (Nat.ne_of_gt (supported L.core mark))]

private theorem budget (L : Layout w T P F) :
    ((T ++ P ++ outside T F).map (sharp w T)).sum ≤ total w T + 2 := by
  rw [sumAppend,sumAppend,treeSum w T (fun _ h => h),pinSum L,RowLedger.sum_eq L,
    Angles.cost L.core (fun q h => (L.marks q).mp h) F]
  have turns := AngleLower.countSurplus L
  have loose := outsideSum L
  omega

private theorem covers (L : Layout w T P F) {x : Cell n} (h : x.1 < w.length) :
    x ∈ T ++ P ++ outside T F := by
  rw [List.mem_append,List.mem_append]
  by_cases t : x ∈ T
  · exact .inl (.inl t)
  by_cases p : Marked w x
  · exact .inl (.inr ((L.marks x).mpr p))
  have free : Free w x := ⟨⟨w[x.1],List.getElem?_eq_getElem h⟩,p⟩
  exact .inr (List.mem_filter.mpr ⟨(L.free x).mpr free,by simp [t]⟩)

/-- It is enough to check a list of disjoint corner sites, without any
lower bound on the costs in the remaining portion of the board. -/
theorem sharpBound (L : Layout w T P F) (s : List (Cell n)) (nd : s.Nodup)
    (here : ∀ x ∈ s, x.1 < w.length) :
    (s.map (sharp w T)).sum ≤ total w T + 2 := by
  apply Nat.le_trans _ (budget L)
  exact select _ _ nd (fun x hx => covers L (here x hx)) (fun _ _ => Nat.le_refl _)

theorem bound (L : Layout w T P F) (s : List (Cell n)) (nd : s.Nodup)
    (here : ∀ x ∈ s, x.1 < w.length) :
    (s.map (fee w T)).sum ≤ total w T + 2 := by
  apply Nat.le_trans _ (budget L)
  exact select _ _ nd (fun x hx => covers L (here x hx)) (fun x _ => le_sharp L.core.nd w x)

end Strip.TurnFee
