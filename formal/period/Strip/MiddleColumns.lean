import Strip.WholeBudget
import Strip.InteriorCuts

/-!
# Contracting the rows between two eleven-row ends

A cut through a column is active when both incident cells are in the
tree. A change in its activity uses one unit. Two active end cuts and at
most one unit therefore force the entire column to be present. All
horizontal incidences in that column can then be charged individually.
-/
namespace Strip.MiddleColumns

open Grid Prune CornerGrid RowLedger VerticalEnds AngleLower Incidence

variable {w : Board} {T P F : Sites} {i : Fin 18} {y z : Nat}

def price (w : Board) (T : Sites) (i : Fin 18) : Nat :=
  ((List.range' 11 (w.length-22)).map (fun r => TurnFee.sharp w T (r,i))).sum

abbrev paid (w : Board) (T : Sites) (u : Bool) (j : Nat) := price w T (xAt u j)

def horiz (w : Board) (T : Sites) (u : Bool) (j : Nat) : Prop :=
  1 ≤ j ∧ j ≤ 17 ∧ ∃ y : Nat, 11 ≤ y ∧ y+12 ≤ w.length ∧
    (y,xAt u j) ∈ T ∧ (y,xAt u (j+1)) ∈ T

def active (w : Board) (T : Sites) (v u : Bool) (i j : Nat) :=
  cell w.length v u i j ∈ T ∧ cell w.length v u (i+1) j ∈ T

def across (w : Board) (T : Sites) (v u : Bool) (i j : Nat) :=
  cell w.length v u i j ∈ T ∧ cell w.length v u i (j+1) ∈ T

theorem left (w : Board) (T : Sites) (u : Bool) : ¬ horiz w T u 0 :=
  fun h => by have := h.1; omega

theorem right (w : Board) (T : Sites) (u : Bool) : ¬ horiz w T u 18 :=
  fun h => by have := h.2.1; omega

private theorem memRow {m r : Nat} (lo : 11 ≤ r) (hi : r+12 ≤ m) :
    r ∈ List.range' 11 (m-22) :=
  List.mem_range'.mpr ⟨r-11,by omega,by omega⟩

theorem unit (w : Board) (T : Sites) (i : Fin 18) (lo : 11 ≤ y) (hi : y+12 ≤ w.length) :
    TurnFee.sharp w T (y,i) ≤ price w T i := by
  let f := fun r => TurnFee.sharp w T (r,i)
  have hit := TurnFee.select f f (s:=[y]) (t:=List.range' 11 (w.length-22)) (by simp)
    (fun x h => (List.mem_singleton.mp h).symm ▸ memRow lo hi) (fun _ _ => Nat.le_refl _)
  simpa only [f,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using hit

theorem pair (w : Board) (T : Sites) (i : Fin 18) (lo : 11 ≤ y) (hi : y+12 ≤ w.length)
    (lo' : 11 ≤ z) (hi' : z+12 ≤ w.length) (ne : y ≠ z) :
    TurnFee.sharp w T (y,i) + TurnFee.sharp w T (z,i) ≤ price w T i := by
  let f := fun r => TurnFee.sharp w T (r,i)
  have sub (x : Nat) (h : x ∈ [y,z]) : x ∈ List.range' 11 (w.length-22) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact memRow (by omega) (by omega)
  have hit := TurnFee.select f f (by simp [ne]) sub (fun _ _ => Nat.le_refl _)
  simpa only [f,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using hit

/-- The cut just above row r. -/
def link (T : Sites) (i : Fin 18) (r : Nat) : Prop :=
  (r-1,i) ∈ T ∧ (r,i) ∈ T

private theorem change (K : Strip.Core.Critical w T) (i : Fin 18) {p q : Nat}
    (lo : 11 ≤ p) (hi : p ≤ q) (diff : link T i p ≠ link T i q) :
    ∃ r, p ≤ r ∧ r < q ∧ 1 ≤ TurnFee.sharp w T (r,i) := by
  induction q with
  | zero => omega
  | succ q ih =>
    have h : p ≤ q := by
      by_cases e : p = q+1
      · exact (diff (congrArg (link T i) e)).elim
      · omega
    by_cases eq : link T i p = link T i q
    · refine ⟨q,h,by omega,?_⟩
      have near : link T i q ≠ link T i (q+1) := fun e => diff (eq.trans e)
      simp only [link,Nat.add_sub_cancel] at near
      have arrow : (q,i) ∈ T ∧ (((q-1,i) ∈ T ∧ (q+1,i) ∉ T) ∨
          ((q-1,i) ∉ T ∧ (q+1,i) ∈ T)) := by
        by_cases m : (q,i) ∈ T
        · refine ⟨m,?_⟩
          by_cases a : (q-1,i) ∈ T <;> by_cases b : (q+1,i) ∈ T <;>
            simp [m,a,b] at near ⊢
        · simp [m] at near
      have vert : degV T (q,i) = 1 := by
        dsimp only [degV]
        rw [if_neg (by omega : q ≠ 0)]
        have up := present K.nd (q-1) i
        have down := present K.nd (q+1) i
        have a := bit K.nd (q-1) (i.val+1)
        have b := bit K.nd (q+1) (i.val+1)
        rw [← up,← down] at arrow
        omega
      rw [TurnFee.sharp,if_pos arrow.1,if_pos vert]
      omega
    · obtain ⟨r,u,v,s⟩ := ih h eq
      exact ⟨r,u,by omega,s⟩

/-- An active cut cannot disappear and return on a column of price at most one. -/
theorem through (K : Strip.Core.Critical w T)
    (a : (10,i) ∈ T ∧ (11,i) ∈ T) (b : (w.length-12,i) ∈ T ∧ (w.length-11,i) ∈ T)
    (small : price w T i ≤ 1) (r : Nat) (lo : 11 ≤ r) (hi : r+11 ≤ w.length) :
    link T i r := by
  apply Classical.byContradiction
  intro no
  have first : link T i 11 := a
  have last : link T i (w.length-11) := by
    unfold link
    rw [show w.length-11-1=w.length-12 by omega]
    exact b
  obtain ⟨x,u,v,p⟩ := change K i (by decide) lo (fun e => no (e ▸ first))
  obtain ⟨y,s,t,q⟩ := change K i lo (by omega : r ≤ w.length-11)
    (fun e => no (e.symm ▸ last))
  have two := pair w T i u (by omega) (by omega : 11 ≤ y) (by omega) (by omega)
  omega

theorem straight (K : Strip.Core.Critical w T) (_big : 23 ≤ w.length)
    (a : (10,i) ∈ T ∧ (11,i) ∈ T) (b : (w.length-12,i) ∈ T ∧ (w.length-11,i) ∈ T)
    (small : price w T i ≤ 1) : ∀ r, 11 ≤ r → r+12 ≤ w.length →
      (r,i) ∈ T ∧ degH T (r,i) ≤ price w T i ∧
      (∀ s, 11 ≤ s → s+12 ≤ w.length → s ≠ r → 0 < degH T (r,i) → degH T (s,i) = 0) := by
  have charge (r : Nat) (lo : 11 ≤ r) (hi : r+12 ≤ w.length) :
      degH T (r,i) ≤ TurnFee.sharp w T (r,i) := by
    have prev := through K a b small r lo (by omega)
    have next := through K a b small (r+1) (by omega) (by omega)
    have vert : degV T (r,i) = 2 := by
      dsimp only [degV]
      rw [if_neg (by omega : r ≠ 0),(present K.nd _ _).mpr prev.1,(present K.nd _ _).mpr next.2]
    rw [TurnFee.sharp,if_pos prev.2,surplus,vert]
    simp
  intro r lo hi
  refine ⟨(through K a b small r lo (by omega)).2,
    Nat.le_trans (charge r lo hi) (unit w T i lo hi),?_⟩
  intro s u v ne pos
  have two := pair w T i u v lo hi ne
  have first := charge r lo hi
  have second := charge s u v
  omega

private theorem swap {α β : Type} (s : List α) (t : List β) (f : α → β → Nat) :
    (s.map (fun x => (t.map (f x)).sum)).sum =
    (t.map (fun y => (s.map (fun x => f x y)).sum)).sum := by
  induction s with
  | nil =>
    induction t with
    | nil => rfl
    | cons _ _ ih => simp at ih ⊢; exact ih
  | cons x s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction t with
    | nil => simp
    | cons y t ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      omega

private theorem reflected (u : Bool) (f : Fin 18 → Nat) :
    ((List.range' 1 18).map (fun j => f (xAt u j))).sum = ((List.finRange 18).map f).sum := by
  let cols := (List.range' 1 18).map (xAt u)
  have all : ∀ i : Fin 18, i ∈ cols := by cases u <;> decide +kernel
  have unique : cols.Nodup := by cases u <;> decide +kernel
  have orig : ∀ i : Fin 18, i ∈ List.finRange 18 := by decide +kernel
  have eq : (cols.map f).sum = ((List.finRange 18).map f).sum :=
    Nat.le_antisymm
      (TurnFee.select f f unique (fun i _ => orig i) (fun _ _ => Nat.le_refl _))
      (TurnFee.select f f (by decide +kernel) (fun i _ => all i) (fun _ _ => Nat.le_refl _))
  simpa only [cols,List.map_map,Function.comp_def] using eq

/-- Summing by reflected columns or by the original rows gives exactly
the same charge. In particular the contraction loses no unit. -/
theorem sumPaid (w : Board) (T : Sites) (u : Bool) :
    ((List.range' 1 18).map (paid w T u)).sum = WholeBudget.center w T := by
  rw [show paid w T u = fun j => price w T (xAt u j) from rfl,reflected]
  unfold price
  rw [swap (List.finRange 18) _ (fun i y => TurnFee.sharp w T (y,i))]
  unfold WholeBudget.center WholeBudget.middle
  generalize List.range' 11 (w.length-22) = rows
  induction rows with
  | nil => rfl
  | cons y rows ih =>
    have add (s t : List Nat) : (s ++ t).sum = s.sum+t.sum := by
      induction s with
      | nil => simp
      | cons _ _ next => simp [next,Nat.add_assoc]
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,add,← ih,List.map_map]
    rfl

/-- Horizontal cuts in a reflected end, including the edge entering
the first row of the middle. -/
theorem endCuts (L : Layout w T P F) (big : 23 ≤ w.length)
    (many : 12*w.length ≤ countWord w+9) (v u : Bool) (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 11) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 18 ∧ active w T v u i j := by
  let k := if v then w.length-i else i
  have ok : 2 ≤ k ∧ k+2 ≤ w.length := by unfold k; split <;> omega
  obtain ⟨c,p,q⟩ := InteriorCuts.horizontal L many k ok.1 ok.2
  let j := if u then 18-c.val else c.val+1
  have eq : xAt u j = c := by
    apply Fin.ext
    cases u <;> simp [xAt,j] <;> omega
  have fit : 1 ≤ j ∧ j ≤ 18 := by unfold j; split <;> omega
  refine ⟨j,fit.1,fit.2,?_⟩
  simp only [active,cell,eq]
  cases v
  · simpa [yAt,k] using And.intro p q
  · simpa [yAt,k,Nat.sub_sub] using And.intro q p

/-- Each vertical cut is crossed by a tree edge in one of the two
end windows or by a horizontal edge recorded in the middle. -/
theorem cross (L : Layout w T P F) (big : 23 ≤ w.length)
    (many : 12*w.length ≤ countWord w+9) (v u : Bool) (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 16) :
    horiz w T u j ∨ ∃ i : Nat, 1 ≤ i ∧ i ≤ 11 ∧
      (across w T v u i j ∨ across w T (!v) u i j) := by
  let k := if u then 18-j else j
  have ok : 2 ≤ k ∧ k ≤ 16 := by unfold k; split <;> omega
  obtain ⟨y,onBoard,p,q⟩ := InteriorCuts.vertical L many big k ok.1 ok.2
  have hit : (y,xAt u j) ∈ T ∧ (y,xAt u (j+1)) ∈ T := by
    cases u
    · have a : xAt false j = ⟨k-1,by omega⟩ := by apply Fin.ext; simp [xAt,k]; omega
      have b : xAt false (j+1) = ⟨k,by omega⟩ := by apply Fin.ext; simp [xAt,k]; omega
      rw [a,b]
      exact ⟨p,q⟩
    · have a : xAt true j = ⟨k,by omega⟩ := by apply Fin.ext; simp [xAt,k]; omega
      have b : xAt true (j+1) = ⟨k-1,by omega⟩ := by apply Fin.ext; simp [xAt,k]; omega
      rw [a,b]
      exact ⟨q,p⟩
  have reflected (i : Nat) (d : Bool) (e : yAt w.length d i = y) :
      across w T v u i j ∨ across w T (!v) u i j := by
    have ok : across w T d u i j := by
      simp only [across,cell,e]
      exact hit
    rcases (show d = v ∨ d = (!v) by cases v <;> cases d <;> decide) with a|b
    · exact .inl (a ▸ ok)
    · exact .inr (b ▸ ok)
  by_cases top : y < 11
  · exact .inr ⟨y+1,by omega,by omega,reflected _ false (by simp [yAt])⟩
  by_cases bot : w.length ≤ y+11
  · exact .inr ⟨w.length-y,by omega,by omega,reflected _ true (by simp [yAt]; omega)⟩
  exact .inl ⟨by omega,by omega,y,by omega,by omega,hit⟩

/-- Convert a one-based column, including the two guards, to the
one-based coordinate used by the row ledger. -/
private def col (u : Bool) (j : Nat) := if u then 19-j else j

private theorem read (K : Strip.Core.Critical w T) (u : Bool) (r j : Nat) (hj : j ≤ 19) :
    X T r (col u j) = 1 ↔ 1 ≤ j ∧ j ≤ 18 ∧ (r,xAt u j) ∈ T := by
  by_cases ok : 1 ≤ j ∧ j ≤ 18
  · have e : col u j = (xAt u j).val+1 := by
      cases u <;> simp [col,xAt] <;> omega
    simp [e,present K.nd,ok.1,ok.2]
  have bad : col u j = 0 ∨ 18 < col u j := by unfold col; split <;> omega
  rw [outside T _ _ bad]
  exact ⟨fun e => by contradiction,fun h => (ok ⟨h.1,h.2.1⟩).elim⟩

private theorem adjacent (K : Strip.Core.Critical w T) (u : Bool) (j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ 18) (free : paid w T u j = 0)
    (r : Nat) (a : 11 ≤ r) (b : r+12 ≤ w.length) (hit : (r,xAt u j) ∈ T) :
    (1 ≤ j-1 ∧ j-1 ≤ 18 ∧ (r,xAt u (j-1)) ∈ T) ↔
    (1 ≤ j+1 ∧ j+1 ≤ 18 ∧ (r,xAt u (j+1)) ∈ T) := by
  have h : degH T (r,xAt u j) =
      X T r (col u (j-1)) + X T r (col u (j+1)) := by
    dsimp only [degH]
    cases u
    · congr 2 <;> simp [xAt,col] <;> omega
    · rw [Nat.add_comm]
      congr 2 <;> simp [xAt,col] <;> omega
  have ne : degH T (r,xAt u j) ≠ 1 := by
    intro one
    have low := Nat.le_trans (TurnFee.le_sharp K.nd w (r,xAt u j)) (unit w T _ a b)
    rw [TurnFee.fee,if_pos hit,if_pos (.inr one)] at low
    unfold paid at free
    omega
  rw [← read K u r (j-1) (by omega),← read K u r (j+1) (by omega)]
  have x := bit K.nd r (col u (j-1))
  have y := bit K.nd r (col u (j+1))
  omega

/-- Without a unit of charge, neither horizontal nor vertical
incidence can change across the corresponding contracted column. -/
theorem zero (K : Strip.Core.Critical w T) (big : 23 ≤ w.length)
    (v u : Bool) (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 18) (free : paid w T u j = 0) :
    (horiz w T u (j-1) ↔ horiz w T u j) ∧
    (active w T v u 11 j ↔ active w T (!v) u 11 j) := by
  constructor
  · constructor
    · rintro ⟨l,_,r,a,b,t,x⟩
      rw [Nat.sub_add_cancel lo] at x
      obtain ⟨_,h,y⟩ := (adjacent K u j lo hi free r a b x).mp ⟨l,by omega,t⟩
      exact ⟨lo,by omega,r,a,b,x,y⟩
    · rintro ⟨_,h,r,a,b,x,y⟩
      obtain ⟨l,_,t⟩ := (adjacent K u j lo hi free r a b x).mpr ⟨by omega,by omega,y⟩
      refine ⟨l,by omega,r,a,b,t,?_⟩
      rwa [Nat.sub_add_cancel lo]
  · have same : link T (xAt u j) 11 = link T (xAt u j) (w.length-11) := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨r,a,b,h⟩ := change K _ (by decide) (by omega) diff
      have pay := unit w T (xAt u j) a (by omega)
      unfold paid at free
      omega
    have e : active w T false u 11 j ↔ active w T true u 11 j := by
      change link T (xAt u j) 11 ↔ _
      rw [same]
      simp only [link,active,cell,yAt,↓reduceIte,Nat.sub_sub]
      exact and_comm
    cases v
    · exact e
    · exact e.symm

end Strip.MiddleColumns
