import Strip.CleanBand
import Strip.BandInsert
import Strip.Pump

/-!
# Inserting two rows at a common swap position

The local replacement preserves the full relation between actual
terminal rows, even when they contain unprescribed cells or a pin
released outside the edited rows. The flanks of the retained
neighbours provide the extra boundary data for internal releases.
-/
namespace Strip.TurnEdit

open Grid Prune TurnRow ColourRun

set_option maxHeartbeats 2000000
variable {p q : Row} {u t w : List Row}

private theorem coincide (a b x z y : Fin 4) (ab : a ≠ b)
    (ax : a ≠ x) (xb : x ≠ b) (bz : b ≠ z) (za : z ≠ a)
    (ay : a ≠ y) (yb : y ≠ b) (xz : x ≠ z) (zy : z ≠ y) : x = y := by omega

/-- Equality for both terminal rows, with no prescription at either terminal. -/
theorem transfer (A : Pattern p q) (x y : Full 18) :
    (rect 18 3).walk x [p] y ↔ (rect 18 3).walk x [p,q,p] y := by
  constructor
  · rintro ⟨v,h,e⟩
    change v = y at e
    subst v
    obtain ⟨z,f⟩ := partialEdge A y h.2.2.2
    exact ⟨y,h,z,f,y,⟨fun i => (f.1 i).symm,h.2⟩,rfl⟩
  · rintro ⟨v,h,z,f,d,g,e⟩
    change d = y at e
    subst d
    refine ⟨v,h,?_⟩
    change v = y
    funext k
    obtain ⟨i,rfl|rfl|rfl⟩ := cols k
    · exact (h.2.2.2 _ _ (A.pl i)).trans (g.2.2.2 _ _ (A.pl i)).symm
    · have a := h.2.1 (L i) (C i) rfl
      have b := h.2.1 (C i) (R i) rfl
      have c := f.2.1 (L i) (C i) rfl
      have d := f.2.1 (C i) (R i) rfl
      have e := g.2.1 (L i) (C i) rfl
      have j := g.2.1 (C i) (R i) rfl
      rw [h.2.2.2 _ _ (A.pl i)] at a
      rw [h.2.2.2 _ _ (A.pr i)] at b
      rw [f.2.2.2 _ _ (A.ql i)] at c
      rw [f.2.2.2 _ _ (A.qr i)] at d
      rw [g.2.2.2 _ _ (A.pl i)] at e
      rw [g.2.2.2 _ _ (A.pr i)] at j
      exact coincide _ _ _ _ _ (A.diff i) a b c d e j (f.1 _) (g.1 _)
    · exact (h.2.2.2 _ _ (A.pr i)).trans (g.2.2.2 _ _ (A.pr i)).symm

theorem context (A : Pattern p q) (u t : List Row) :
    (rect 18 3).can (u++p::t) ↔ (rect 18 3).can (u++p::q::p::t) := by
  have eq (x y : Full 18) : (rect 18 3).walk x (u++p::t) y ↔
      (rect 18 3).walk x (u++p::q::p::t) y := by
    change (rect 18 3).walk x (u++([p]++t)) y ↔ (rect 18 3).walk x (u++([p,q,p]++t)) y
    simp only [Machine.walk_append,transfer A]
  simp only [Machine.can,Machine.finished,Machine.ends,eq]

private theorem inside {T : List (Cell 18)} {y s : Nat}
    {D : Colours w T} (B : Band w T y 8) (W : Word (k:=6) D y 8)
    (h : Inner y 8 s) (sw : Turn.CanSwap D s) :
    ∃ (u t : List Row) (p q : Row) (A : Pattern p q),
      w = u ++ p :: t ∧ Surround u t A := by
  have lo := h.1
  have hi := h.2
  have top := B.run.1
  have valid : s < w.length := by omega
  let p := w[s]
  let u := w.take s
  let t := w.drop (s+1)
  have eq : w = u ++ p :: t := by
    unfold u p t
    rw [←List.drop_eq_getElem_cons valid,List.take_append_drop]
  have len : u.length = s := by simp [u]; omega
  let l := fun i => left D (triple 6 i) s
  let r := fun i => right D (triple 6 i) s
  let q := put (fun i => some (r i)) (fun _ => none) (fun i => some (l i))
  have placedHere (k : Fin 18) (c : Fin 4) (a : Placed w (s,k) c) : p k = some c := by
    obtain ⟨z,hz,hc⟩ := a
    have same : p = z := Option.some.inj ((List.getElem?_eq_getElem valid).symm.trans hz)
    rw [same]
    exact hc
  have ll (i : Pos) := (W.actual s (by omega) (by omega) i).1
  have rr (i : Pos) := (W.actual s (by omega) (by omega) i).2
  have centre (i : Pos) : p (C i) = none := by
    cases e : p (C i) with
    | none => rfl
    | some c =>
      exact False.elim ((B.core.sub _ (tree B (triple 6 i) h)).2
        ⟨c,p,List.getElem?_eq_getElem valid,e⟩)
  have x : r 0 ≠ 1 := by
    have guard : left D (triple 6 0) (s+1) ≠ 1 :=
      D.proper.border _ (.inl ⟨_,(W.actual (s+1) (by omega) hi 0).1⟩) (.inr (.inr (.inl rfl)))
    rw [(leftFrame B D (triple 6 0) h rfl).2] at guard
    exact guard
  have z : l 5 ≠ 1 := by
    have guard : right D (triple 6 5) (s+1) ≠ 1 :=
      D.proper.border _ (.inl ⟨_,(W.actual (s+1) (by omega) hi 5).2⟩) (.inr (.inr (.inr rfl)))
    rw [(rightFrame B D (triple 6 5) h rfl).2] at guard
    exact guard
  let A : Pattern p q :=
    ⟨l,r,fun i => placedHere _ _ (ll i),fun i => placedHere _ _ (rr i),centre,
     fun i => putL _ _ _ i,fun i => putR _ _ _ i,fun i => putC _ _ _ i,
     fun i => (W.distinct s h i).1,sw,x,z⟩
  refine ⟨u,t,p,q,A,eq,?_,?_,?_,?_⟩
  · omega
  · simp [t]; omega
  · intro i v near
    rw [len] at near
    refine ⟨left D (triple 6 i) v,?_,?_,?_⟩
    · rw [←eq]
      exact (W.actual v (by omega) (by omega) i).1
    · rcases near with a|a
      · have d := (W.along v (by omega) (by omega) i).1
        rw [a] at d
        exact d
      · subst v
        exact (W.along s (by omega) hi i).1.symm
    · intro atSide
      obtain ⟨a,b⟩ := leftFrame B D (triple 6 i) h (by simp only [triple]; omega)
      rcases near with e|e
      · rw [show v = s-1 by omega]
        exact a
      · rw [e]
        exact b
  · intro i v near
    rw [len] at near
    refine ⟨right D (triple 6 i) v,?_,?_,?_⟩
    · rw [←eq]
      exact (W.actual v (by omega) (by omega) i).2
    · rcases near with a|a
      · have d := (W.along v (by omega) (by omega) i).2
        rw [a] at d
        exact d
      · subst v
        exact (W.along s (by omega) hi i).2.symm
    · intro atSide
      obtain ⟨a,b⟩ := rightFrame B D (triple 6 i) h (by simp only [triple]; omega)
      rcases near with e|e
      · rw [show v = s-1 by omega]
        exact a
      · rw [e]
        exact b

theorem locate (found : CleanBand.Found w 8) :
    ∃ (u t : List Row) (p q : Row) (A : Pattern p q),
      w = u ++ p :: t ∧ Surround u t A := by
  obtain ⟨T,_,_,y,D,_,_,_,B,W⟩ := found
  obtain ⟨s,lo,hi,sw⟩ := Turn.position W (b:=y+1) (by omega) (by omega)
  exact inside B W (by unfold Inner; omega) sw

private theorem use (A : Pattern p q) (k : Fin 4) (col : (rect 18 3).colors q k) :
    (rect 18 3).colors p k := by
  obtain ⟨v,h⟩ := col
  obtain ⟨i,rfl|rfl|rfl⟩ := cols v
  · exact ⟨R i,(A.pr i).trans ((A.ql i).symm.trans h)⟩
  · rw [A.qc] at h
    contradiction
  · exact ⟨L i,(A.pl i).trans ((A.qr i).symm.trans h)⟩

theorem palette (A : Pattern p q) (old : (rect 18 3).minimal (u++p::t)) :
    (rect 18 3).budget ((rect 18 3).seen (u++p::q::p::t)) := by
  obtain ⟨cs,sz,ok⟩ := old.1
  refine ⟨cs,sz,?_⟩
  rintro k ⟨v,mem,col⟩
  apply ok
  simp only [List.mem_append,List.mem_cons] at mem
  rcases mem with h|rfl|rfl|rfl|h
  · exact ⟨v,by simp [h],col⟩
  · exact ⟨v,by simp,col⟩
  · exact ⟨p,by simp,use A k col⟩
  · exact ⟨v,by simp,col⟩
  · exact ⟨v,by simp [h],col⟩

theorem sizes (A : Pattern p q) (u t : List Row) :
    (u++p::q::p::t).length = (u++p::t).length + 2 ∧
    countWord (u++p::q::p::t) = countWord (u++p::t) + 24 := by
  have n : ((List.finRange 18).filter (fun i => decide (i.val%3 ≠ 1))).length = 12 := by decide
  have e (s : Row) (le : ∀ i, (s (L i)).isSome = true)
      (ri : ∀ i, (s (R i)).isSome = true) (ce : ∀ i, s (C i) = none) : pinCount s = 12 := by
    have h : (fun i => (s i).isSome) = (fun i => decide (i.val%3 ≠ 1)) := by
      funext i
      obtain ⟨j,rfl|rfl|rfl⟩ := cols i
      · rw [le,eq_comm,decide_eq_true_eq]
        simp only [L,triple]; omega
      · rw [ce]
        change false = decide ((3*j.val+1)%3 ≠ 1)
        rw [eq_comm,decide_eq_false_iff_not]
        omega
      · rw [ri,eq_comm,decide_eq_true_eq]
        simp only [R,triple]; omega
    unfold pinCount
    rw [h,n]
  have a := e p (by simp [A.pl]) (by simp [A.pr]) A.pc
  have b := e q (by simp [A.ql]) (by simp [A.qr]) A.qc
  have add (l r : List Row) : countWord (l++r) = countWord l + countWord r :=
    Pump.weight_append _ _ _
  rw [add,add]
  simp only [countWord,List.map_cons,List.sum_cons,a,b,List.length_append,List.length_cons]
  omega

theorem insert (A : Pattern p q) (old : (rect 18 3).minimal (u++p::t))
    (around : Surround u t A) (many : 2 < countWord (u++p::t)) :
    (rect 18 3).minimal (u++p::q::p::t) :=
  BandInsert.combine old around many (fun sol => old.2.1 ((context A u t).mpr sol))
    (palette A old)

/-- Two more rows and precisely twenty-four more pins. -/
theorem grow (old : (rect 18 3).minimal w) (large : 75 < w.length)
    (above : 12*w.length < countWord w + 10) :
    ∃ v, (rect 18 3).minimal v ∧ v.length = w.length + 2 ∧ countWord v = countWord w + 24 := by
  obtain ⟨u,t,p,q,A,eq,around⟩ := locate (CleanBand.eight old above large)
  subst w
  exact ⟨_,insert A old around (by omega),sizes A u t⟩

end Strip.TurnEdit
