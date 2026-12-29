import Strip.ShortRows

/-!
# Equality of the ordinary walk relations and the exact board splice

The last full row of a grid walk is itself prescribed by the relation.
At each centre, requiring one particular final colour is equivalent to
forbidding its partner in the final two-colour list. Thus two-terminal
equivalence suffices even when the final full row is held fixed.
-/
namespace Strip.ShortWalk

open Grid Prune ColourRun Truncate ShortWord ShortPhysical ShortChain ShortTransfer
  TurnRow ShortRows

set_option maxHeartbeats 2000000
variable {w u t : List Row} {T : List (Cell 18)} {D : Colours w T}
  {y n m s : Nat} {k : Nat → Nat} {l r a b : Pos → Column}
  {x z : Full 18}

def FitsLast (n : Nat) (l r : Column) (x z : Colour) : Prop :=
  ∃ g : Column, x ≠ g 0 ∧ g n = z ∧ (∀ t, t < n → g t ≠ g (t+1)) ∧
    ∀ t, t ≤ n → g t ≠ l t ∧ g t ≠ r t

private theorem four : ∀ x a b : Colour, x ≠ a → x ≠ b → a ≠ b →
    ∀ u, u ≠ a → u ≠ b → (u ≠ fourth x a b ↔ u = x) := by
  unfold fourth
  decide

private theorem last_iff {l r : Column} {x z : Colour} (ne : l n ≠ r n) :
    FitsLast n l r x z ↔
    z ≠ l n ∧ z ≠ r n ∧ Can n l r x (fourth z (l n) (r n)) := by
  constructor
  · rintro ⟨g,top,last,along,h⟩
    have ⟨a,b⟩ := h n (by omega)
    subst z
    exact ⟨a,b,g,top,(four _ _ _ a b ne _ a b).mpr rfl,along,h⟩
  · rintro ⟨a,b,g,top,bot,along,h⟩
    obtain ⟨u,v⟩ := h n (by omega)
    exact ⟨g,top,(four _ _ _ a b ne _ u v).mp bot,along,h⟩

def Witness (n : Nat) (l r : Pos → Column) (x z : Full 18) : Prop :=
  ∀ i, x (TurnRow.L i) ≠ l i 0 ∧ x (TurnRow.R i) ≠ r i 0 ∧
    z (TurnRow.L i) = l i n ∧ z (TurnRow.R i) = r i n ∧
    FitsLast n (l i) (r i) (x (C i)) (z (C i))

theorem read (walk : (rect 18 3).walk x (rows n l r) z) : Witness n l r x z := by
  obtain ⟨f,init,path,last⟩ := (trace_iff _ _ _ _).mp walk
  rw [size] at last
  have step (s : Nat) (h : s ≤ n) := path s _ (atRow l r h)
  intro i
  have westAt (s : Nat) (h : s ≤ n) := (step s h).2.2.2 _ _ (lineL l r s i)
  have eastAt (s : Nat) (h : s ≤ n) := (step s h).2.2.2 _ _ (lineR l r s i)
  rw [← init,← last]
  refine ⟨?_,?_,westAt n (by omega),eastAt n (by omega),fun s => f (s+1) (C i),
    (step 0 (by omega)).1 _,rfl,fun s h => (step (s+1) (by omega)).1 _,?_⟩
  · rw [← westAt 0 (by omega)]
    exact (step 0 (by omega)).1 _
  · rw [← eastAt 0 (by omega)]
    exact (step 0 (by omega)).1 _
  · intro s h
    rw [← westAt s h,← eastAt s h]
    exact ⟨((step s h).2.1 _ _ (show (TurnRow.L i).val + 1 = (C i).val from rfl)).symm,
      (step s h).2.1 _ _ (show (C i).val + 1 = (TurnRow.R i).val from rfl)⟩

def full (l r g : Pos → Column) (s : Nat) : Full 18 :=
  put (fun i => l i s) (fun i => g i s) (fun i => r i s)

theorem build (P : Proper n l r) (H : Witness n l r x z) :
    (rect 18 3).walk x (rows n l r) z := by
  let g : Pos → Column := fun i => Classical.choose (H i).2.2.2.2
  have col (i : Pos) : x (C i) ≠ g i 0 ∧ g i n = z (C i) ∧
      (∀ t, t < n → g i t ≠ g i (t+1)) ∧
      ∀ t, t ≤ n → g i t ≠ l i t ∧ g i t ≠ r i t :=
    Classical.choose_spec (H i).2.2.2.2
  let f : Nat → Full 18 := fun j => match j with
    | 0 => x
    | s+1 => full l r g s
  refine (trace_iff _ _ _ _).mpr ⟨f,rfl,?_,?_⟩
  · intro s p atS
    have lt := (List.getElem?_eq_some_iff.mp atS).choose
    rw [size] at lt
    have le : s ≤ n := by omega
    have e : p = line l r s := Option.some.inj (atS.symm.trans (atRow l r le))
    subst p
    change (rect 18 3).edge (f s) (line l r s) (full l r g s)
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      cases s with
      | zero =>
        change x j ≠ full l r g 0 j
        obtain ⟨i,rfl|rfl|rfl⟩ := cols j
        · rw [full,putL]
          exact (H i).1
        · rw [full,putC]
          exact (col i).1
        · rw [full,putR]
          exact (H i).2.1
      | succ s =>
        change full l r g s j ≠ full l r g (s+1) j
        obtain ⟨i,rfl|rfl|rfl⟩ := cols j
        · simp only [full,putL]
          exact (P.along i s le).1
        · simp only [full,putC]
          exact (col i).2.2.1 s le
        · simp only [full,putR]
          exact (P.along i s le).2
    · intro j k adj
      obtain ⟨i,rfl|rfl|rfl⟩ := cols j
      · have e : k = C i := Fin.ext adj.symm
        rw [e,full,putL,putC]
        exact ((col i).2.2.2 s le).1.symm
      · have e : k = TurnRow.R i := Fin.ext adj.symm
        rw [e,full,putC,putR]
        exact ((col i).2.2.2 s le).2
      · let h : Pos := ⟨i.val+1,by simp only [TurnRow.R,triple] at adj; omega⟩
        have e : k = TurnRow.L h := Fin.ext
          (by simp only [TurnRow.L,h,triple]; simp only [TurnRow.R,triple] at adj; omega)
        rw [e,full,putR,putL]
        exact P.across i h rfl s le
    · intro j side
      rcases side with e | e
      · rw [show j = TurnRow.L 0 from Fin.ext e,full,putL]
        exact (P.frame s le).1
      · rw [show j = TurnRow.R 5 from Fin.ext (show j.val = 17 by omega),full,putR]
        exact (P.frame s le).2
    · intro j c h
      obtain ⟨i,rfl|rfl|rfl⟩ := cols j
      · rw [lineL] at h
        rw [full,putL]
        exact Option.some.inj h
      · rw [lineC] at h
        contradiction
      · rw [lineR] at h
        rw [full,putR]
        exact Option.some.inj h
  · rw [size]
    change full l r g n = z
    funext j
    obtain ⟨i,rfl|rfl|rfl⟩ := cols j
    · rw [full,putL]
      exact (H i).2.2.1.symm
    · rw [full,putC]
      exact (col i).2.1
    · rw [full,putR]
      exact (H i).2.2.2.1.symm

private theorem exchange (P : Proper n l r) (Q : Proper m a b)
    (first : ∀ i, l i 0 = a i 0 ∧ r i 0 = b i 0)
    (last : ∀ i, l i n = a i m ∧ r i n = b i m)
    (can : ∀ i u v, Can n (l i) (r i) u v ↔ Can m (a i) (b i) u v) :
    (rect 18 3).walk x (rows n l r) z ↔ (rect 18 3).walk x (rows m a b) z := by
  have eq : Witness n l r x z ↔ Witness m a b x z := by
    apply forall_congr'
    intro i
    obtain ⟨fl,fr⟩ := first i
    obtain ⟨ll,lr⟩ := last i
    rw [last_iff (P.diff i n (by omega)),last_iff (Q.diff i m (by omega)),
      fl,fr,ll,lr,can]
  exact ⟨fun h => build Q (eq.mp (read h)),fun h => build P (eq.mpr (read h))⟩

/-- The same incoming full row and the same outgoing full row work
before and after the edit, without assumptions on their centre colours. -/
theorem transfer (W : Word (k:=6) D y 17) (K : Shortens D y k) (x z : Full 18) :
    (rect 18 3).walk x (before D y) z ↔ (rect 18 3).walk x (after D y k) z := by
  refine exchange (oldProper W) (properties W K) ?_ ?_ (fun i => K.2.2.2.1 _ i.isLt)
  · intro i
    simp [start]
  · intro i
    simp [finish (k i.val) (K.1 _ i.isLt)]

theorem context (W : Word (k:=6) D y 17) (K : Shortens D y k) (u t : List Row) :
    (rect 18 3).can (u ++ before D y ++ t) ↔ (rect 18 3).can (u ++ after D y k ++ t) := by
  simp only [Machine.can,Machine.finished,Machine.ends,Machine.walk_append,transfer W K]

theorem lenBefore (D : Colours w T) (y : Nat) : (before D y).length = 15 :=
  size 14 _ _
theorem lenAfter (D : Colours w T) (y : Nat) (k : Nat → Nat) : (after D y k).length = 13 :=
  size 12 _ _

theorem shape (B : Band w T y 17) (W : Word (k:=6) D y 17) :
    ∃ u t, w = u ++ before D y ++ t ∧ u.length = y+1 ∧ 0 < t.length := by
  let u := w.take (y+1)
  let a := w.drop (y+1)
  have room := B.run.1
  have len : 16 ≤ a.length := by simp [a]; omega
  have mid : a.take 15 = before D y := by
    refine List.ext_getElem (by rw [lenBefore,List.length_take]; omega) ?_
    intro s bound avail
    have h : s ≤ 14 := by rw [lenBefore] at avail; omega
    have valid : y+1+s < w.length := by omega
    have got : (before D y)[s]? = some (line (fun i => west D y i.val)
        (fun i => east D y i.val) s) := atRow _ _ h
    rw [List.getElem?_eq_getElem avail,Option.some.injEq] at got
    rw [got,List.getElem_take,List.getElem_drop]
    funext j
    have here (i : Pos) : pos i.val = i := Fin.ext (by simp only [pos]; omega)
    have placed (b : Fin 18) (c : Colour) (p : Placed w (y+1+s,b) c) : w[y+1+s] b = some c := by
      obtain ⟨v,loc,val⟩ := p
      have e : w[y+1+s] = v := Option.some.inj ((List.getElem?_eq_getElem valid).symm.trans loc)
      rw [e]
      exact val
    obtain ⟨i,rfl|rfl|rfl⟩ := cols j
    · rw [lineL,west,here]
      exact placed _ _ (W.actual (y+1+s) (by omega) (by omega) i).1
    · rw [lineC]
      cases eq : w[y+1+s] (C i) with
      | none => rfl
      | some c =>
        have inside : Inner y 17 (y+1+s) := by unfold Inner; omega
        exact False.elim ((B.core.sub _ (tree B (triple 6 i) inside)).2
          ⟨c,_,List.getElem?_eq_getElem valid,eq⟩)
    · rw [lineR,east,here]
      exact placed _ _ (W.actual (y+1+s) (by omega) (by omega) i).2
  refine ⟨u,a.drop 15,?_,?_,?_⟩
  · rw [← mid,List.append_assoc,List.take_append_drop]
    exact (List.take_append_drop _ _).symm
  · simp [u]; omega
  · rw [List.length_drop]; omega

private theorem per (l r : Pos → Column) (s : Nat) : pinCount (line l r s) = 12 := by
  have h : (fun j => (line l r s j).isSome) = (fun j => decide (j.val%3 ≠ 1)) := by
    funext j
    obtain ⟨i,rfl|rfl|rfl⟩ := cols j
    · rw [lineL,Option.isSome_some,eq_comm,decide_eq_true_eq]
      simp only [TurnRow.L,triple]; omega
    · rw [lineC]
      change false = decide ((3*i.val+1)%3 ≠ 1)
      rw [eq_comm,decide_eq_false_iff_not]
      omega
    · rw [lineR,Option.isSome_some,eq_comm,decide_eq_true_eq]
      simp only [TurnRow.R,triple]; omega
  unfold pinCount
  rw [h]
  decide

private theorem cost (n : Nat) (l r : Pos → Column) :
    countWord (rows n l r) = 12*(n+1) := by
  have all (xs : List Nat) : ((xs.map (line l r)).map pinCount).sum = 12*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,per,ih,List.length_cons]
      omega
  rw [countWord,rows,all,List.length_range]

theorem sizes (_W : Word (k:=6) D y 17) (_K : Shortens D y k) (u t : List Row) :
    (u ++ after D y k ++ t).length + 2 = (u ++ before D y ++ t).length ∧
    countWord (u ++ after D y k ++ t) + 24 = countWord (u ++ before D y ++ t) := by
  have add (a b : List Row) : countWord (a++b) = countWord a + countWord b :=
    Pump.weight_append _ _ _
  simp only [List.length_append,lenBefore,lenAfter,add]
  rw [before,after,cost,cost]
  omega

theorem budget (B : Band w T y 17) (W : Word (k:=6) D y 17)
    (_K : Shortens D y k) (eq : w = u ++ before D y ++ t) :
    (rect 18 3).budget ((rect 18 3).seen (u ++ after D y k ++ t)) := by
  obtain ⟨cs,sz,use⟩ := B.minimal.1
  refine ⟨cs,sz,?_⟩
  rintro d ⟨v,mem,has⟩
  apply use
  have fromCell {p : Cell 18} (h : Placed w p d) : (rect 18 3).seen w d := by
    obtain ⟨r,loc,val⟩ := h
    exact ⟨r,List.mem_of_getElem? loc,p.2,val⟩
  simp only [List.mem_append] at mem
  rcases mem with (h|h)|h
  · exact ⟨v,by rw [eq]; simp [h],has⟩
  · obtain ⟨s,hs,ev⟩ := List.mem_map.mp h
    subst v
    have le : s ≤ 12 := Nat.le_of_lt_succ (List.mem_range.mp hs)
    obtain ⟨j,hj⟩ := has
    obtain ⟨i,rfl|rfl|rfl⟩ := cols j
    · rw [lineL] at hj
      have b := (pick_bounds (k i.val) s le).1
      have a := (W.actual (y+1+pick (k i.val) s) (by omega) (by omega) (pos i.val)).1
      have same := Option.some.inj hj
      subst d
      exact fromCell a
    · rw [lineC] at hj
      contradiction
    · rw [lineR] at hj
      have b := (pick_bounds (k i.val) s le).1
      have a := (W.actual (y+1+pick (k i.val) s) (by omega) (by omega) (pos i.val)).2
      have same := Option.some.inj hj
      subst d
      exact fromCell a
  · exact ⟨v,by rw [eq]; simp [h],has⟩

end Strip.ShortWalk
