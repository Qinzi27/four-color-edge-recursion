import Strip.ChainPanel
import Strip.Pump

/-!
# Reading an editable interval on the actual grid

A clean interval with n+3 rows has n+1 editable rows.  We read the
ordered pairs and recover the phase of each group from its first
downward incidence.  The retained rows need not have free centres.
The count and the unused colour are checked again after replacement.
-/
namespace Strip.PanelRead
open Grid TurnRow ColourRun ChainPanel Prune
set_option maxHeartbeats 2200000

variable {w : Board} {T : List (Cell 18)} {y n : Nat} (D : Colours w T)

def read (y : Nat) : Panel := fun t i =>
  (left D (triple 6 i) (y+1+t), right D (triple 6 i) (y+1+t))

def phases (y : Nat) : Phase := fun i => decide (down D (triple 6 i) (y+1) = D.alpha)

private theorem inner {t : Nat} (ht : t ≤ n) : Inner y (n+3) (y+1+t) := by
  unfold Inner
  omega

theorem phaseAt (W : Word (k:=6) D y (n+3)) (i : Fin 6) (t : Nat) (ht : t ≤ n) :
    ChainRelease.active (phases D y i) t = true ↔ down D (triple 6 i) (y+1+t) = D.alpha := by
  induction t with
  | zero => simp [ChainRelease.active,phases]
  | succ t ih =>
    have rev : ChainRelease.active (phases D y i) (t+1) =
        !(ChainRelease.active (phases D y i) t) := by
      unfold ChainRelease.active
      by_cases even : t%2=0
      · simp [even,show (t+1)%2 ≠ 0 by omega]
      · simp [even,show (t+1)%2 = 0 by omega]
    have flip := W.alternate _ (inner ht) i
    rw [←Nat.add_assoc,←W.join _ (inner (by omega : t ≤ n)) (inner ht) i] at flip
    rw [←Nat.add_assoc,rev,Bool.not_eq_true',←Bool.not_eq_true,ih (by omega),flip]
    exact ⟨Classical.byContradiction, fun eq ne => ne eq⟩

theorem valid (W : Word (k:=6) D y (n+3)) :
    Valid D.alpha (phases D y) (read D y) n := by
  refine ⟨?_,fun _ h => W.across _ (inner h),fun t h => W.along (y+1+t) (by omega) (by omega),?_⟩
  · intro i
    refine ⟨fun _ le => (W.distinct _ (inner le) i).1,?_,?_⟩
    · intro t le
      obtain ⟨a,b⟩ := W.actual (y+1+t) (by omega) (by omega) i
      exact ⟨(avoid D ⟨_,a⟩).symm,(avoid D ⟨_,b⟩).symm⟩
    · intro t lt closed
      have nev : down D (triple 6 i) (y+1+t) ≠ D.alpha := by
        intro eq
        have h := (phaseAt D W i t (by omega)).mpr eq
        simp [closed] at h
      have sw := W.freeze _ (inner (by omega : t ≤ n)) (inner lt) i nev
      exact .inr (Prod.ext sw.1 sw.2)
  · intro t lt i side
    have sw := W.sides _ (inner (by omega : t ≤ n)) (inner lt) i side
    exact Prod.ext sw.1 sw.2

theorem segment (B : Band w T y (n+3)) (W : Word (k:=6) D y (n+3))
    (t : Nat) (le : t ≤ n) : w[y+1+t]? = some (row (read D y) t) := by
  have bound := B.run.1
  have ok : y+1+t < w.length := by omega
  rw [List.getElem?_eq_getElem ok]
  apply congrArg some
  funext k
  have pin (i : Fin 18) (a : Fin 4) (ha : Placed w (y+1+t,i) a) :
      w[y+1+t] i = some a := by
    obtain ⟨r,where',e⟩ := ha
    have eq := Option.some.inj ((List.getElem?_eq_getElem ok).symm.trans where')
    rw [eq]
    exact e
  obtain ⟨i,rfl|rfl|rfl⟩ := cols k
  · rw [rowL]
    exact pin _ _ (W.actual _ (by omega) (by omega) i).1
  · rw [rowC]
    cases eq : w[y+1+t] (C i) with
    | none => rfl
    | some c => exact False.elim ((B.core.sub _ (tree B (triple 6 i) (inner le))).2
        ⟨c,_,List.getElem?_eq_getElem ok,eq⟩)
  · rw [rowR]
    exact pin _ _ (W.actual _ (by omega) (by omega) i).2

theorem split (B : Band w T y (n+3)) (W : Word (k:=6) D y (n+3)) :
    ∃ u s : Board, w = u ++ rows (read D y) n ++ s ∧ u.length = y+1 ∧ 0 < s.length := by
  have bound := B.run.1
  let r := w.drop (y+1)
  have size : r.length = w.length - (y+1) := by simp [r]
  have part : r.take (n+1) = rows (read D y) n := by
    apply List.ext_getElem (by simp only [List.length_take,length]; omega)
    intro t ht hk
    have le : t ≤ n := by rw [length] at hk; omega
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem ht,←List.getElem?_eq_getElem hk,
      List.getElem?_take_of_lt (by omega)]
    unfold r
    rw [List.getElem?_drop,segment D B W _ le,rows,List.getElem?_map,List.getElem?_range (by omega)]
    rfl
  refine ⟨w.take (y+1),r.drop (n+1),?_,by simp; omega,by simp only [List.length_drop]; omega⟩
  rw [←part,List.append_assoc,List.take_append_drop]
  exact (List.take_append_drop _ _).symm

theorem pins (X : Panel) (t : Nat) : pinCount (row X t) = 12 := by
  have f : (fun i => (row X t i).isSome) = (fun i => decide (i.val%3 ≠ 1)) := by
    funext i
    obtain ⟨j,rfl|rfl|rfl⟩ := cols i
    · rw [rowL,Option.isSome_some,eq_comm,decide_eq_true_eq]
      simp only [L,triple]; omega
    · rw [rowC]
      change false = decide ((3*j.val+1)%3 ≠ 1)
      rw [eq_comm,decide_eq_false_iff_not]
      omega
    · rw [rowR,Option.isSome_some,eq_comm,decide_eq_true_eq]
      simp only [R,triple]; omega
  rw [pinCount,f]
  decide

theorem mass (u s : Board) (X : Panel) (n : Nat) :
    countWord (u ++ rows X n ++ s) = countWord u + (n+1)*12 + countWord s := by
  have add (a b : Board) : countWord (a++b) = countWord a + countWord b :=
    Pump.weight_append _ _ _
  rw [add,add]
  have h : countWord (rows X n) = (n+1)*12 := by
    simp only [countWord,rows,List.map_map,Function.comp_def,pins,List.map_const',
      List.sum_replicate_nat,List.length_range]
  rw [h]

theorem absent {u s : Board} {X Y : Panel} {m : Nat} {p : Phase}
    (eq : w = u ++ rows X n ++ s) (h : Valid D.alpha p Y m) :
    ∀ x, ¬ Placed (u ++ rows Y m ++ s) x D.alpha := by
  rintro x ⟨v,loc',a⟩
  have mem := List.mem_of_getElem? loc'
  have outer (e : v ∈ w) : False := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp e
    exact D.unused (i,x.2) ⟨v,hi,a⟩
  simp only [List.mem_append] at mem
  rcases mem with (before|mid)|after
  · exact outer (by rw [eq]; simp [before])
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mid
    have le : t ≤ m := Nat.le_of_lt_succ (List.mem_range.mp ht)
    obtain ⟨i,e|e|e⟩ := cols x.2
    · rw [e,rowL] at a
      exact (h.alt i |>.avoids t le).1 (Option.some.inj a).symm
    · rw [e,rowC] at a
      contradiction
    · rw [e,rowR] at a
      exact (h.alt i |>.avoids t le).2 (Option.some.inj a).symm
  · exact outer (by rw [eq]; simp [after])

theorem palette {α : Fin 4} (unused : ∀ x, ¬ Placed w x α) :
    (rect 18 3).budget ((rect 18 3).seen w) := by
  have size : ∀ a : Fin 4, (([0,1,2,3] : List (Fin 4)).filter (fun z => z != a)).length ≤ 3 := by
    decide
  refine ⟨_,size α,?_⟩
  rintro d ⟨r,hr,i,val⟩
  obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp hr
  have ne : d ≠ α := fun e => unused (t,i) ⟨r,ht,e ▸ val⟩
  exact List.mem_filter.mpr ⟨(show ∀ a : Fin 4, a ∈ [0,1,2,3] by decide) d,by simp [ne]⟩

end Strip.PanelRead
