import Strip.Turn

/-!
# The exact row replacement p → p,q,p

Each triple has two pins and a free centre. In the middle row the two
pins exchange places. The three consecutive centres have the same two
available colours. Thus the two copies of p agree in any ordinary walk.
-/
namespace Strip.TurnRow

open Grid Prune

set_option maxHeartbeats 2000000

abbrev Row := Pins 18
abbrev Pos := Fin 6
def L (i : Pos) := (ColourRun.triple 6 i).l
def C (i : Pos) := (ColourRun.triple 6 i).c
def R (i : Pos) := (ColourRun.triple 6 i).r

structure Pattern (p q : Row) where
  l : Pos → Fin 4
  r : Pos → Fin 4
  pl : ∀ i, p (L i) = some (l i)
  pr : ∀ i, p (R i) = some (r i)
  pc : ∀ i, p (C i) = none
  ql : ∀ i, q (L i) = some (r i)
  qr : ∀ i, q (R i) = some (l i)
  qc : ∀ i, q (C i) = none
  diff : ∀ i, l i ≠ r i
  cross : ∀ i j : Pos, i.val+1 = j.val → l i ≠ r j
  start : r 0 ≠ 1
  stop : l 5 ≠ 1

structure Surround (u t : List Row) {p q : Row} (A : Pattern p q) : Prop where
  hi : 0 < u.length
  lo : 0 < t.length
  left : ∀ i s, (s+1 = u.length ∨ s = u.length+1) →
    ∃ d, Placed (u++p::t) (s,L i) d ∧ d ≠ A.l i ∧ (i.val = 0 → d = A.r i)
  right : ∀ i s, (s+1 = u.length ∨ s = u.length+1) →
    ∃ d, Placed (u++p::t) (s,R i) d ∧ d ≠ A.r i ∧ (i.val = 5 → d = A.l i)

variable {p q : Row}

def group (k : Fin 18) : Pos := ⟨k.val/3,by omega⟩
def put {α : Type} (a b c : Pos → α) (k : Fin 18) :=
  if k.val%3 = 0 then a (group k) else
  if k.val%3 = 1 then b (group k) else c (group k)

theorem putL {α : Type} (a b c : Pos → α) (i : Pos) : put a b c (L i) = a i := by
  have e : group (L i) = i := Fin.ext (by simp only [group,L,ColourRun.triple]; omega)
  rw [put,e,if_pos (by simp only [L,ColourRun.triple]; omega)]

theorem putC {α : Type} (a b c : Pos → α) (i : Pos) : put a b c (C i) = b i := by
  have e : group (C i) = i := Fin.ext (by simp only [group,C,ColourRun.triple]; omega)
  rw [put,e,if_neg (by simp only [C,ColourRun.triple]; omega),
    if_pos (by simp only [C,ColourRun.triple]; omega)]

theorem putR {α : Type} (a b c : Pos → α) (i : Pos) : put a b c (R i) = c i := by
  have e : group (R i) = i := Fin.ext (by simp only [group,R,ColourRun.triple]; omega)
  rw [put,e,if_neg (by simp only [R,ColourRun.triple]; omega),
    if_neg (by simp only [R,ColourRun.triple]; omega)]

theorem cols (k : Fin 18) : ∃ i : Pos, k = L i ∨ k = C i ∨ k = R i := by
  refine ⟨group k,?_⟩
  simp only [Fin.ext_iff,L,C,R,ColourRun.triple,group]
  omega

theorem partialEdge (A : Pattern p q) (x : Full 18)
    (fits : ∀ k c, p k = some c → x k = c) :
    ∃ z, (rect 18 3).edge x q z := by
  have fresh : ∀ a b c : Fin 4, ∃ d : Fin 4, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  let u (i : Pos) := fresh (x (C i)) (A.l i) (A.r i)
  let d := fun i => Classical.choose (u i)
  have ok (i : Pos) : x (C i) ≠ d i ∧ A.l i ≠ d i ∧ A.r i ≠ d i :=
    Classical.choose_spec (u i)
  refine ⟨put A.r d A.l,?_,?_,?_,?_⟩
  · intro k
    obtain ⟨i,rfl|rfl|rfl⟩ := cols k
    · rw [putL,fits _ _ (A.pl i)]
      exact A.diff i
    · rw [putC]
      exact (ok i).1
    · rw [putR,fits _ _ (A.pr i)]
      exact (A.diff i).symm
  · intro j k adj
    obtain ⟨i,rfl|rfl|rfl⟩ := cols j
    · have e : k = C i := Fin.ext adj.symm
      rw [e,putL,putC]
      exact (ok i).2.2
    · have e : k = R i := Fin.ext adj.symm
      rw [e,putC,putR]
      exact (ok i).2.1.symm
    · let m : Pos := ⟨i.val+1,by simp only [R,ColourRun.triple] at adj; omega⟩
      have e : k = L m := Fin.ext (by simp only [L,m,ColourRun.triple]; simp only [R,ColourRun.triple] at adj; omega)
      rw [e,putR,putL]
      exact A.cross i m rfl
  · intro k side
    rcases side with left | right
    · rw [show k = L 0 by exact Fin.ext left,putL]
      exact A.start
    · rw [show k = R 5 by exact Fin.ext (show k.val = 17 by omega),putR]
      exact A.stop
  · intro k a h
    obtain ⟨i,rfl|rfl|rfl⟩ := cols k
    · rw [A.ql] at h
      exact (putL _ _ _ i).trans (Option.some.inj h)
    · rw [A.qc] at h
      contradiction
    · rw [A.qr] at h
      exact (putR _ _ _ i).trans (Option.some.inj h)

end Strip.TurnRow
