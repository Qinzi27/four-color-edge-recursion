import Strip.TurnFee
import Strip.CornerGrid
import Strip.CapEndCost

/-!
# The sharp fee from a three-by-three binary window

Coordinates passed to read are one-based on both axes, with false
padding outside the board. The neighbouring diagonals have distinct
coordinates even at the boundary. Counting them in these coordinates
avoids identifying a padding position with an actual cell.
-/

namespace Strip.LocalNine

open Grid Prune Cells TreeCount RowLedger VerticalEnds AngleLower

variable {n : Nat} {T : List (Cell n)} {w : List (Pins n)}

def key (x : Cell n) : Nat × Nat := (x.1+1,x.2.val+1)

def read (T : List (Cell n)) (r c : Nat) := decide ((r,c) ∈ T.map key)

theorem injective {x z : Cell n} (e : key x = key z) : x = z := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact Prod.ext (by omega) (Fin.ext (by omega))

theorem atCell (T : List (Cell n)) (y : Nat) (i : Fin n) :
    read T (y+1) (i.val+1) = true ↔ (y,i) ∈ T := by
  rw [read,decide_eq_true_eq]
  change key (y,i) ∈ T.map key ↔ _
  constructor
  · intro h
    obtain ⟨a,m,e⟩ := List.mem_map.mp h
    exact injective e ▸ m
  · exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

private theorem nodup (nd : T.Nodup) : (T.map key).Nodup := by
  induction T with
  | nil => simp
  | cons x T ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro h
    obtain ⟨y,mem,e⟩ := List.mem_map.mp h
    exact no (injective e ▸ mem)

private def diagonals (y c : Nat) := [(y,c),(y,c+2),(y+2,c),(y+2,c+2)]

private def active (T : List (Cell n)) (y c : Nat) (p : Nat × Nat) :=
  read T (y+1) p.2 && read T p.1 (c+1) && read T p.1 p.2

private theorem diagonal (y : Nat) (i : Fin n) (p : Cell n) :
    key p ∈ (diagonals y i.val).filter (active T y i.val) ↔ p ∈ Angles.bends T (y,i) := by
  obtain ⟨r,j⟩ := p
  simp only [List.mem_filter,key,diagonals,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,active,Bool.and_eq_true,atCell,Angles.mem_bends,Angles.Square,
    Angles.rowArm,Angles.colArm]
  constructor
  · rintro ⟨dir,⟨a,b⟩,t⟩
    exact ⟨t,by omega,by omega,a,b⟩
  · rintro ⟨t,h,v,a,b⟩
    exact ⟨by omega,⟨a,b⟩,t⟩

private theorem count (nd : T.Nodup) (y : Nat) (i : Fin n) :
    (Angles.bends T (y,i)).length =
      ((diagonals y i.val).filter (active T y i.val)).length := by
  let A := (Angles.bends T (y,i)).map key
  let B := (diagonals y i.val).filter (active T y i.val)
  have a : A.Nodup := nodup (filtered _ _ nd)
  have b : B.Nodup := filtered _ _ (by simp [diagonals])
  have all : A.length = B.length := by
    apply Nat.le_antisymm
    · apply Degree.card_le a
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact (diagonal y i x).mpr hx
    · apply Degree.card_le b
      rintro ⟨r,c⟩ h
      have seen := (List.mem_filter.mp h).2
      have mem : (r,c) ∈ T.map key :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp seen).2
      obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
      rw [← eq] at h ⊢
      exact List.mem_map.mpr ⟨x,(diagonal y i x).mp h,rfl⟩
  simpa only [A,B,List.length_map] using all

private theorem consLen {α : Type} (f : α → Bool) (x : α) (s : List α) :
    ((x::s).filter f).length = (f x).toNat + (s.filter f).length := by
  cases e : f x <;> simp [e,Nat.add_comm]

def bends (l r u d ul ur dl dr : Bool) : Nat :=
  (l && u && ul).toNat + ((r && u && ur).toNat +
    ((l && d && dl).toNat + (r && d && dr).toNat))

theorem fourBends (nd : T.Nodup) (y : Nat) (i : Fin n) :
    (Angles.bends T (y,i)).length =
      bends (read T (y+1) i.val) (read T (y+1) (i.val+2))
        (read T y (i.val+1)) (read T (y+2) (i.val+1))
        (read T y i.val) (read T y (i.val+2))
        (read T (y+2) i.val) (read T (y+2) (i.val+2)) := by
  rw [count nd]
  simp only [diagonals,consLen,active,List.filter_nil,List.length_nil,Nat.add_zero,bends]

theorem emptyTop (T : List (Cell n)) (c : Nat) : read T 0 c = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,_,e⟩ := List.mem_map.mp (of_decide_eq_true h)
  have a := (Prod.mk.inj e).1
  omega

theorem bitEq (nd : T.Nodup) (y c : Nat) : (read T (y+1) c).toNat = X T y c := by
  have eq : read T (y+1) c = true ↔ 0 < X T y c := by
    rw [read,decide_eq_true_eq,seen]
    constructor
    · intro h
      obtain ⟨⟨r,i⟩,t,e⟩ := List.mem_map.mp h
      obtain ⟨a,b⟩ := Prod.mk.inj e
      have same : r = y := by omega
      subst r
      exact ⟨i,b,t⟩
    · rintro ⟨i,h,t⟩
      exact List.mem_map.mpr ⟨(y,i),t,Prod.ext rfl h⟩
  have b := bit nd y c
  cases e : read T (y+1) c <;> simp [e] at eq ⊢ <;> omega

theorem horizontal (nd : T.Nodup) (y : Nat) (i : Fin n) :
    (read T (y+1) i.val).toNat + (read T (y+1) (i.val+2)).toNat = degH T (y,i) := by
  rw [bitEq nd,bitEq nd]
  rfl

theorem vertical (nd : T.Nodup) (y : Nat) (i : Fin n) :
    (read T y (i.val+1)).toNat + (read T (y+2) (i.val+1)).toNat = degV T (y,i) := by
  cases y with
  | zero => rw [emptyTop,bitEq nd]; rfl
  | succ y => rw [bitEq nd,bitEq nd]; rfl

/-- Inputs are a rim indicator, the tree bit, the four arms and the
four diagonals of the local window. Subtraction is done only after
adding the product in the tree branch. -/
def charge (rim t l r u d ul ur dl dr : Bool) : Nat :=
  let h := l.toNat + r.toNat
  let v := u.toNat + d.toNat
  if t then rim.toNat + (2 + v*h - (v+h))
  else if v+h = 0 then 2 else v+h - 1 - bends l r u d ul ur dl dr

theorem exact (nd : T.Nodup) (w : List (Pins n)) (y : Nat) (i : Fin n) :
    TurnFee.sharp w T (y,i) =
      charge (Corners.rim w (y,i)) (read T (y+1) (i.val+1))
        (read T (y+1) i.val) (read T (y+1) (i.val+2))
        (read T y (i.val+1)) (read T (y+2) (i.val+1))
        (read T y i.val) (read T y (i.val+2))
        (read T (y+2) i.val) (read T (y+2) (i.val+2)) := by
  have a := degreeSurplus nd (y,i)
  have b := TurnFee.degreeEq T (y,i)
  simp only [TurnFee.sharp,charge,atCell,horizontal nd,vertical nd,← b,
    Angles.extra,← fourBends nd]
  split
  · omega
  · rfl

/-- A lower estimate when only the upper and the two horizontal
neighbours have been inspected. It vanishes at a non-tree site. -/
def pending (rim t l r u : Bool) : Nat :=
  let h := l.toNat + r.toNat
  if t then rim.toNat + (if h = 1 ∨ (h = 0 ∧ u = false) then 1 else 0) else 0

theorem pending_le (e t l r u d ul ur dl dr : Bool) :
    pending e t l r u ≤ charge e t l r u d ul ur dl dr := by
  cases t
  · exact Nat.zero_le _
  cases l <;> cases r <;> cases u <;> cases d <;>
    simp [pending,charge] <;> omega

section Ends

open Strip.Core CornerGrid

variable {w : Board} {T : Sites} {v h : Bool} {a b : Nat}

private def rowIndex (m : Nat) (v : Bool) (a : Nat) := if v then m-a+1 else a
private def colIndex (h : Bool) (b : Nat) := if h then 18-b+1 else b

private theorem inside (K : Critical w T) {r c : Nat} (ok : read T r c = true) :
    1 ≤ r ∧ r ≤ w.length ∧ 1 ≤ c ∧ c ≤ 18 := by
  obtain ⟨p,t,e⟩ := List.mem_map.mp (of_decide_eq_true ok)
  obtain ⟨z,hz⟩ := (K.sub _ t).1
  have hi : p.1 < w.length := (List.getElem?_eq_some_iff.mp hz).choose
  obtain ⟨r',c'⟩ := Prod.mk.inj e
  omega

private theorem markRead (K : Critical w T) (big : 23 ≤ w.length) (v h : Bool)
    (a b : Nat) (la : a ≤ 12) (lb : b ≤ 10) :
    mark w.length T v h a b = read T (rowIndex w.length v a) (colIndex h b) := by
  by_cases start : a = 0 ∨ b = 0
  · have no : read T (rowIndex w.length v a) (colIndex h b) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have bad := inside K yes
      unfold rowIndex colIndex at bad
      repeat' first | omega | split at bad
    rw [no]
    rcases start with e | e <;> simp [mark,e]
  have y : rowIndex w.length v a = yAt w.length v a + 1 := by
    cases v <;> simp [rowIndex,yAt] <;> omega
  have x : colIndex h b = (xAt h b).val + 1 := by
    cases h <;> simp [colIndex,xAt] <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [y,x,atCell]
  simp [mark,cell,show 0 < a by omega,show 0 < b by omega]

private theorem flipH (e t l r u d ul ur dl dr : Bool) :
    charge e t r l u d ur ul dr dl = charge e t l r u d ul ur dl dr := by
  have eq : bends r l u d ur ul dr dl = bends l r u d ul ur dl dr := by unfold bends; omega
  simp only [charge,eq,Nat.add_comm r.toNat l.toNat]

private theorem flipV (e t l r u d ul ur dl dr : Bool) :
    charge e t l r d u dl dr ul ur = charge e t l r u d ul ur dl dr := by
  have eq : bends l r d u dl dr ul ur = bends l r u d ul ur dl dr := by unfold bends; omega
  simp only [charge,eq,Nat.add_comm d.toNat u.toNat]

/-- The same calculation using only the binary table of an open cap. -/
def window (X : Nat → Nat → Bool) (a b : Nat) :=
  charge (a == 1 || b == 1) (X a b)
    (X a (b-1)) (X a (b+1)) (X (a-1) b) (X (a+1) b)
    (X (a-1) (b-1)) (X (a-1) (b+1)) (X (a+1) (b-1)) (X (a+1) (b+1))

/-- For every orientation, the 11 by 9 cap uses at most 12 by 10
input bits and its exact fee agrees with the critical-tree definition. -/
theorem corner (K : Critical w T) (big : 23 ≤ w.length) (v h : Bool)
    (a b : Nat) (la : 1 ≤ a) (ha : a ≤ 11) (lb : 1 ≤ b) (hb : b ≤ 9) :
    TurnFee.sharp w T (cell w.length v h a b) =
      window (mark w.length T v h) a b := by
  let y := yAt w.length v a
  let c := (xAt h b).val
  have boundary : Corners.rim w (cell w.length v h a b) = (a == 1 || b == 1) := by
    apply Bool.eq_iff_iff.mpr
    cases v <;> cases h <;> simp [Corners.rim,cell,yAt,xAt] <;> omega
  have ym : rowIndex w.length v (a-1) = if v then y+2 else y := by
    cases v <;> simp [rowIndex,yAt,y] <;> omega
  have yc : rowIndex w.length v a = y+1 := by
    cases v <;> simp [rowIndex,yAt,y] <;> omega
  have yp : rowIndex w.length v (a+1) = if v then y else y+2 := by
    cases v <;> simp [rowIndex,yAt,y] <;> omega
  have xm : colIndex h (b-1) = if h then c+2 else c := by
    cases h <;> simp [colIndex,xAt,c] <;> omega
  have xc : colIndex h b = c+1 := by
    cases h <;> simp [colIndex,xAt,c] <;> omega
  have xp : colIndex h (b+1) = if h then c else c+2 := by
    cases h <;> simp [colIndex,xAt,c] <;> omega
  unfold cell at boundary ⊢
  rw [exact K.nd,boundary,window]
  simp (disch := omega) only [markRead K big,ym,yc,yp,xm,xc,xp]
  unfold y c
  cases v <;> cases h <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact (flipH _ _ _ _ _ _ _ _ _ _).symm
  · exact (flipV _ _ _ _ _ _ _ _ _ _).symm
  · exact ((flipH _ _ _ _ _ _ _ _ _ _).trans (flipV _ _ _ _ _ _ _ _ _ _)).symm

end Ends

section Cap

open Grid Prune Cells Strip.Core Incidence CornerGrid SevenCorner SevenCornerGrid

variable {w : Board} {T P F : Sites} {j : Nat}

def half (X : Nat → Nat → Bool) : Nat :=
  (tall.map (fun p => LocalNine.window X p.1 p.2)).sum

theorem exactHalf (K : Critical w T) (big : 23 ≤ w.length) (v h : Bool) :
    ((patch w.length v h).map (TurnFee.sharp w T)).sum =
    half (mark w.length T v h) := by
  unfold patch half
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hk
  exact LocalNine.corner K big v h i k (by omega) (by omega) (by omega) (by omega)

private theorem add (s t : List Nat) : (s ++ t).sum = s.sum + t.sum := by
  induction s with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem cost (K : Critical w T) (big : 23 ≤ w.length) (v : Bool) :
    CapEndCost.cost w T v =
      half (mark w.length T v false) + half (mark w.length T v true) := by
  rw [CapEndCost.cost,side,List.map_append,add,exactHalf K big,exactHalf K big]

theorem minimum (L : Layout w T P F) (real : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v h : Bool) :
    6 ≤ half (mark w.length T v h) := by
  rw [← exactHalf L.core big]
  have nd : (patch w.length v h).Nodup := by
    have pair := List.nodup_append.mp (disjoint big)
    have whole : (side w.length v).Nodup := by
      cases v
      · exact pair.1
      · exact pair.2.1
    have bits := List.nodup_append.mp whole
    cases h
    · exact bits.1
    · exact bits.2.1
  apply Nat.le_trans _ (TurnFee.select (TurnFee.fee w T) _ nd
    (fun _ h => h) (fun x _ => TurnFee.le_sharp L.core.nd w x))
  rw [patch,List.map_map]
  exact smallBox L real big many v h

/-- Choose an orientation so the less expensive half is read first. -/
theorem split (L : Layout w T P F) (real : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v : Bool) :
    ∃ h : Bool, let a := half (mark w.length T v h)
                let b := half (mark w.length T v (!h))
                let c := CapEndCost.cost w T v
                a+b=c ∧ 6 ≤ a ∧ a ≤ b ∧
                (c ≤ 13 → a ≤ 6 ∧ b ≤ 7) ∧
                (c ≤ 14 → (a ≤ 6 ∧ b ≤ 8) ∨ (a ≤ 7 ∧ b ≤ 7)) ∧
                (c ≤ 16 → (a ≤ 6 ∧ b ≤ 10) ∨ (a ≤ 7 ∧ b ≤ 9) ∨ (a ≤ 8 ∧ b ≤ 8)) := by
  have eq := cost L.core big v
  have a := minimum L real big many v false
  have b := minimum L real big many v true
  by_cases l : half (mark w.length T v false) ≤ half (mark w.length T v true)
  · refine ⟨false,?_⟩
    simp only [Bool.not_false]
    omega
  · refine ⟨true,?_⟩
    simp only [Bool.not_true]
    omega

end Cap

section PaletteProjection
open Grid Prune Cells Cost Strip.Core CornerGrid ColourRun Incidence

/-- The supported non-tree cells. This description reads only membership
in the region, bounds and adjacency. -/
def contact (w : Board) (T : Sites) (p : Cell 18) :=
  Here w p ∧ p ∉ T ∧ ∃ x ∈ T, Touch x p

/-- A common assignment to pin colours and edge labels. Each proposed
replacement colour only has to work against the retained adjacent pins.
This relaxation is a necessary condition for all single-pin releases. -/
structure Palette (w : Board) (T : Sites) where
  missing : Fin 4
  allowed : missing = 0 ∨ missing = 3
  pin : Cell 18 → Fin 4
  label : Cell 18 → Cell 18 → Fin 4
  excluded : ∀ p, contact w T p → pin p ≠ missing
  rimPin : ∀ p, contact w T p → Border w p → pin p ≠ 0
  proper : ∀ p q, contact w T p → contact w T q → Touch p q → pin p ≠ pin q
  release : ∀ p, contact w T p → ∃ a : Fin 4, a ≠ pin p ∧
    (Border w p → a ≠ 0) ∧ ∀ q, contact w T q → Touch p q → a ≠ pin q
  shared : ∀ x y, x ∈ T → y ∈ T → Touch x y → label x y = label y x
  readPin : ∀ x p, x ∈ T → contact w T p → Touch x p → label x p = pin p
  different : ∀ x p q, x ∈ T → Here w p → Here w q → Touch x p → Touch x q →
    label x p = label x q → p = q
  rimLabel : ∀ x p, x ∈ T → Here w p → Touch x p → Border w x → label x p ≠ 0

private def exchange (a b c : Fin 4) := if c = a then b else if c = b then a else c

private theorem revertSwap (a b c : Fin 4) :
    exchange a b (exchange a b c) = c := by
  unfold exchange
  repeat' first | omega | split

private theorem normalize (a : Fin 4) :
    ∃ f : Fin 4 → Fin 4, (∀ i j, f i = f j → i = j) ∧ f 1 = 0 ∧ (f a = 0 ∨ f a = 3) := by
  let g := exchange 1 0
  have inj (i j : Fin 4) (h : g i = g j) : i = j :=
    (revertSwap 1 0 i).symm.trans ((congrArg g h).trans (revertSwap 1 0 j))
  by_cases zero : g a = 0
  · exact ⟨g,inj,rfl,.inl zero⟩
  let k := exchange (g a) 3
  refine ⟨fun i => k (g i),?_,?_,.inr ?_⟩
  · intro i j e
    exact inj _ _ ((revertSwap (g a) 3 (g i)).symm.trans
      ((congrArg k e).trans (revertSwap (g a) 3 (g j))))
  · change exchange (g a) 3 0 = 0
    rw [exchange,if_neg (Ne.symm zero),if_neg (by decide)]
  · change exchange (g a) 3 (g a) = 3
    simp [exchange]

theorem palette {w : Board} {T P F : Sites} (L : Layout w T P F)
    (h : (rect 18 3).minimal w) (many : 2 < countWord w) : Nonempty (Palette w T) := by
  obtain ⟨C⟩ := obtainColours h L many
  obtain ⟨f,inj,zero,ok⟩ := normalize C.alpha
  have mark {p} (hp : contact w T p) : Marked w p := by
    obtain ⟨here,off,x,tx,adj⟩ := hp
    exact Classical.byContradiction fun no => off (Tight.closed L.core tx adj ⟨here,no⟩)
  have ins {x p} (tx : x ∈ T) (atP : Here w p) (adj : Touch x p) :
      Inside w (T.erase x) p := by
    apply (other L.core tx p).mpr
    refine ⟨?_,Ne.symm (apart adj)⟩
    by_cases tr : p ∈ T
    · exact .inr tr
    · exact .inl (mark ⟨atP,tr,x,tx,adj⟩)
  have nz {a} (ne : a ≠ 1) : f a ≠ 0 := fun eq => ne (inj _ _ (eq.trans zero.symm))
  refine ⟨⟨f C.alpha,ok,fun p => f (C.letter p),fun x p => f (C.edge x p),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun _ hp e => avoid C (mark hp) (inj _ _ e)
  · exact fun p hp b => nz (C.proper.border p (.inl (mark hp)) b)
  · exact fun p q hp hq a e => C.proper.edge p q (.inl (mark hp)) (.inl (mark hq)) a (inj _ _ e)
  · intro p hp
    obtain ⟨g,good,ne⟩ := changed h (placed C (mark hp))
    refine ⟨f (g p),fun e => ne (inj _ _ e),fun b => nz (good.border p hp.1 b),?_⟩
    intro q hq adj e
    exact good.edge p q hp.1 hq.1 adj
      ((inj _ _ e).trans (good.pin q _ (placed C (mark hq)) (Ne.symm (apart adj))).symm)
  · exact fun x y tx ty a => congrArg f (C.symm x y tx ty a)
  · exact fun x p tx hp _ => congrArg f ((C.omitted x tx).pin p _ (placed C (mark hp)))
  · exact fun x p q tx hp hq a b e => Tight.distinct L.core tx (C.omitted x tx)
      (ins tx hp a) (ins tx hq b) a b (inj _ _ e)
  · exact fun x p tx hp adj border => nz
      (Tight.avoidsFrame L.core tx (C.omitted x tx) border adj (ins tx hp adj))

end PaletteProjection

end Strip.LocalNine
