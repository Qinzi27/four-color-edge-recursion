import Strip.BandRelease
import Strip.TurnRow

/-!
# All single-pin releases under insertion of two rows

A turn replaces p with p, q, p, interchanging the letters of each
group in q. Every exterior release extends through the two new rows.
For an interior release one first extends a colouring that omits the
selected centre. The three new centres are then filled by BandRelease.
-/

namespace Strip.BandInsert

open Grid Prune Cells Core BandRelease

set_option maxHeartbeats 1800000

abbrev Rw := Pins 18
abbrev Col := Fin 18
abbrev Board := List Rw

variable {u s : Board} {p q : Rw} {g : Cell 18 → Fin 4} {c : Col}

def back (a t : Nat) := if t ≤ a then t else t-2

def inflate (a : Nat) (g : Cell 18 → Fin 4) (z : Full 18) (v : Cell 18) :=
  if v.1 = a+1 then z v.2 else g (back a v.1,v.2)

theorem rowEq (u s : Board) (p q : Rw) (t : Nat) (ne : t ≠ u.length+1) :
    (u++p::q::p::s)[t]? = (u++p::s)[back u.length t]? := by
  unfold back
  by_cases before : t < u.length
  · simp only [if_pos (Nat.le_of_lt before),List.getElem?_append_left before]
  by_cases eq : t = u.length
  · subst t; simp
  rw [if_neg (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),
      show t-u.length = (t-2-u.length)+1+1 by omega]
  simp

private theorem shape {E F : Cell 18 → Prop} (z : Full 18)
    (step : (rect 18 3).edge (fun i => g (u.length,i)) q z)
    (edge : ∀ i j, Here (u++p::s) i → Here (u++p::s) j → E i → E j → Touch i j → g i ≠ g j)
    (border : ∀ i, Here (u++p::s) i → Border (u++p::s) i → g i ≠ 1)
    (old : ∀ t i, F (t,i) → t ≠ u.length+1 → E (back u.length t,i)) :
    (∀ i, Here (u++p::q::p::s) i → Border (u++p::q::p::s) i → inflate u.length g z i ≠ 1) ∧
    (∀ i j, Here (u++p::q::p::s) i → Here (u++p::q::p::s) j → F i → F j → Touch i j →
      inflate u.length g z i ≠ inflate u.length g z j) := by
  let w := u++p::q::p::s
  let h := u.length
  let v := u++p::s
  let f := inflate h g z
  have real (t : Nat) (i : Col) (here : Here w (t,i)) (ne : t ≠ h+1) :
      Here v (back h t,i) := by
    obtain ⟨r,e⟩ := here
    exact ⟨r,(rowEq u s p q t ne).symm.trans e⟩
  have vert (t : Nat) (i : Col) (a : Here w (t,i)) (b : Here w (t+1,i))
      (x : F (t,i)) (y : F (t+1,i)) :
      f (t,i) ≠ f (t+1,i) := by
    by_cases top : t = h
    · subst t
      simpa [f,inflate,back] using step.1 i
    by_cases mid : t = h+1
    · subst t
      simpa [f,inflate,back,show ¬ h+1+1 ≤ h by omega] using Ne.symm (step.1 i)
    have bot : t+1 ≠ h+1 := by omega
    have next : back h t + 1 = back h (t+1) := by unfold back; split <;> split <;> omega
    simp only [f,inflate,if_neg mid,if_neg bot]
    exact edge _ _ (real _ _ a mid) (real _ _ b bot) (old _ _ x mid)
      (old _ _ y bot) (.inl (.inl ⟨next,rfl⟩))
  have fw (r t : Nat) (i k : Col) (a : Here w (r,i)) (b : Here w (t,k))
      (x : F (r,i)) (y : F (t,k))
      (adj : Forward (r,i) (t,k)) : f (r,i) ≠ f (t,k) := by
    simp only [Forward] at adj
    rcases adj with ⟨rfl,rfl⟩ | ⟨rfl,near⟩
    · exact vert r i a b x y
    by_cases mid : r = h+1
    · simpa [f,inflate,mid] using step.2.1 i k near
    simp only [f,inflate,if_neg mid]
    exact edge _ _ (real _ _ a mid) (real _ _ b mid) (old _ _ x mid)
      (old _ _ y mid) (.inl (.inr ⟨rfl,near⟩))
  constructor
  · rintro ⟨t,i⟩ here rim
    simp only [Border,List.length_append,List.length_cons,inflate] at rim ⊢
    split
    · exact step.2.2.1 i (by omega)
    · rename_i ne
      apply border _ (real t i here ne)
      simp only [Border,List.length_append,List.length_cons,back]
      split <;> omega
  · rintro ⟨r,i⟩ ⟨t,k⟩ a b x y (adj | adj)
    · exact fw r t i k a b x y adj
    · exact Ne.symm (fw t r k i b a y x adj)

theorem grow (ok : Outside (u++p::s) c u.length u.length g) (z : Full 18)
    (step : (rect 18 3).edge (fun i => g (u.length,i)) q z) :
    Outside (u++p::q::p::s) c u.length (u.length+2) (inflate u.length g z) := by
  have move (t : Nat) (i : Col) (outside : ¬ Line c u.length (u.length+2) (t,i))
      (ne : t ≠ u.length+1) : ¬ Line c u.length u.length (back u.length t,i) := by
    simp only [Line,back] at *
    split <;> omega
  obtain ⟨b,e⟩ := shape (E := fun r => ¬ Line c u.length u.length r)
    (F := fun r => ¬ Line c u.length (u.length+2) r) z step ok.edge ok.border move
  refine ⟨?_,b,e⟩
  · rintro ⟨t,i⟩ d ⟨r,loc,mark⟩
    simp only [inflate] at loc mark ⊢
    split
    · rename_i eq
      subst t
      simp at loc
      subst r
      exact step.2.2.2 i d mark
    · rename_i ne
      exact ok.pin _ _ ⟨r,(rowEq u s p q t ne).symm.trans loc,mark⟩

open TurnRow
def Near (i j : Col) := i.val+1=j.val ∨ j.val+1=i.val
def Side (i : Col) := i.val = 0 ∨ i.val+1 = 18

structure Arm (u s : Board) (p q : Rw) (i c : Col) (a b : Fin 4) : Prop where
  top : p i = some a
  mid : q i = some b
  outer : ∀ t, (t+1=u.length ∨ t=u.length+1) →
    ∃ d, Placed (u++p::s) (t,i) d ∧ d ≠ a ∧ (Side i → d = b)
  close : Near i c
  other : ∀ j, Near i j → j ≠ c → ¬Side i ∧ ∃ d e, p j = some d ∧ q j = some e

variable {A : Pattern p q} {i : Col} {a b : Fin 4}

theorem armL (around : Surround u s A) (k : Pos) :
    Arm u s p q (L k) (C k) (A.l k) (A.r k) := by
  refine ⟨A.pl k,A.ql k,?_,by unfold Near; exact .inl rfl,?_⟩
  · intro t h
    obtain ⟨d,ok,diff,frame⟩ := around.left k t h
    exact ⟨d,ok,diff,fun side => frame (by simp [Side,L,ColourRun.triple] at side; omega)⟩
  · intro j near ne
    simp only [Near,L,C,ColourRun.triple,ne_eq,Fin.ext_iff] at near ne
    let k' : Pos := ⟨k.val-1,by omega⟩
    have eq : j = R k' := by apply Fin.ext; simp only [R,k',ColourRun.triple]; omega
    refine ⟨by simp only [Side,L,ColourRun.triple]; omega,?_⟩
    rw [eq]
    exact ⟨_,_,A.pr k',A.qr k'⟩

theorem armR (around : Surround u s A) (k : Pos) :
    Arm u s p q (R k) (C k) (A.r k) (A.l k) := by
  refine ⟨A.pr k,A.qr k,?_,by unfold Near; exact .inr rfl,?_⟩
  · intro t h
    obtain ⟨d,ok,diff,frame⟩ := around.right k t h
    exact ⟨d,ok,diff,fun side => frame (by simp [Side,R,ColourRun.triple] at side; omega)⟩
  · intro j near ne
    simp only [Near,R,C,ColourRun.triple,ne_eq,Fin.ext_iff] at near ne
    let k' : Pos := ⟨k.val+1,by omega⟩
    have eq : j = L k' := by apply Fin.ext; simp only [L,k',ColourRun.triple]; omega
    refine ⟨by simp only [Side,R,ColourRun.triple]; omega,?_⟩
    rw [eq]
    exact ⟨_,_,A.pl k',A.ql k'⟩

theorem classify {i j : Col} {t r : Nat} (step : Touch (t,i) (r,j)) :
    (t=r ∧ Near i j) ∨ (j=i ∧ (r+1=t ∨ t+1=r)) := by
  simp only [Touch,Forward] at step
  unfold Near
  rcases step with (⟨a,e⟩|⟨a,e⟩)|(⟨a,e⟩|⟨a,e⟩)
  · exact .inr ⟨e.symm,.inr a⟩
  · exact .inl ⟨a,.inl e⟩
  · exact .inr ⟨e,.inl a⟩
  · exact .inl ⟨a.symm,.inr e⟩

theorem original (h : (rect 18 3).minimal (u++p::s)) (arm : Arm u s p q i c a b)
    (many : 2 < countWord (u++p::s)) :
    ∃ g, Outside (u++p::s) c u.length u.length g := by
  have loc : Placed (u++p::s) (u.length,i) a := ⟨p,by simp,arm.top⟩
  obtain ⟨g,good,_⟩ := changed h loc
  obtain ⟨P,_,nd,_,marks,_,count,_⟩ := Cells.enumerate (u++p::s)
  obtain ⟨f,ok⟩ := Cost.start h nd marks (by omega)
  have pin : Marked (u++p::s) (u.length,i) := ⟨_,loc⟩
  have frame := ok.border _ (.inl pin)
  rw [ok.pin _ _ loc] at frame
  refine ⟨_,restore good loc frame ?_⟩
  rintro ⟨r,j⟩ _ step miss
  rcases classify step with ⟨e,near⟩ | ⟨e,v⟩
  · subst r
    have ne : j ≠ c := fun e => miss ⟨Nat.le_refl _,Nat.le_refl _,e⟩
    obtain ⟨_,d,_,mark,_⟩ := arm.other j near ne
    have side : Placed (u++p::s) (u.length,j) d := ⟨p,by simp,mark⟩
    have diff := ok.edge _ _ (.inl pin) (.inl ⟨d,side⟩) step
    rw [ok.pin _ _ loc,ok.pin _ _ side] at diff
    exact ⟨_,side,diff⟩
  · subst j
    obtain ⟨d,mark,diff,_⟩ := arm.outer r (by omega)
    exact ⟨_,mark,diff.symm⟩

def new (u s : Board) (p q : Rw) := u++p::q::p::s

theorem inBand {t : Nat} (lo : u.length ≤ t) (hi : t ≤ u.length+2)
    (p q : Rw) (s : Board) :
    (new u s p q)[t]? = some (if t=u.length+1 then q else p) := by
  have cases : t=u.length ∨ t=u.length+1 ∨ t=u.length+2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [new]

theorem centre (around : Surround u s A) (k : Pos) :
    Clear (new u s p q) (C k) u.length (u.length+2) := by
  intro t lo hi
  have here := inBand lo hi p q s
  constructor
  · refine ⟨⟨_,here⟩,?_⟩
    rintro ⟨d,r,loc,mark⟩
    have eq := Option.some.inj (loc.symm.trans here)
    subst r
    simp only at mark
    split at mark <;> simp [A.pc,A.qc] at mark
  · simp only [Border,new,List.length_append,List.length_cons,C,ColourRun.triple]
    have u0 := around.hi
    have s0 := around.lo
    omega

theorem marked {t : Nat} (lo : u.length ≤ t) (hi : t ≤ u.length+2)
    (s : Board) (hp : p i = some a) (hq : q i = some b) :
    Placed (new u s p q) (t,i) (if t=u.length+1 then b else a) := by
  refine ⟨_,inBand lo hi p q s,?_⟩
  simp only
  split <;> assumption

theorem aboveBelow {r t : Nat} (lo : u.length ≤ t) (hi : t ≤ u.length+2)
    (near : r+1=t ∨ t+1=r) (arm : Arm u s p q i c a b) :
    ∃ d, Placed (new u s p q) (r,i) d ∧
      (Side i → d = if t=u.length+1 then a else b) := by
  by_cases here : u.length ≤ r ∧ r ≤ u.length+2
  · refine ⟨_,marked here.1 here.2 s arm.top arm.mid,?_⟩
    intro _
    split <;> split <;> omega
  have out : back u.length r + 1 = u.length ∨ back u.length r = u.length+1 := by
    unfold back; split <;> omega
  obtain ⟨d,⟨l,e,h⟩,_,eq⟩ := arm.outer _ out
  refine ⟨d,⟨l,(rowEq u s p q r (by omega)).trans e,h⟩,?_⟩
  rw [if_neg (by omega)]
  exact eq

theorem room {t : Nat} {d α : Fin 4} (around : Surround u s A)
    (lo : u.length ≤ t) (hi : t ≤ u.length+2) (arm : Arm u s p q i c a b)
    (pin : Placed (new u s p q) (t,i) d)
    (missing : ∀ x, ¬ Placed (new u s p q) x α) :
    ∃ z, Spare (new u s p q) (t,c) (t,i) d z := by
  apply spare missing pin
  · rintro ⟨r,j⟩ _ adj ne
    rcases classify adj with ⟨e,near⟩ | ⟨e,v⟩
    · subst r
      have diff : j ≠ c := fun h => ne (by rw [h])
      obtain ⟨_,x,y,hx,hy⟩ := arm.other j near diff
      exact ⟨_,marked lo hi s hx hy⟩
    · subst j
      obtain ⟨col,mark,_⟩ := aboveBelow lo hi v arm
      exact ⟨col,mark⟩
  · intro side
    have onSide : Side i := by
      have u0 := around.hi
      have s0 := around.lo
      simp only [Border,new,List.length_append,List.length_cons] at side
      unfold Side
      omega
    refine ⟨if t=u.length+1 then a else b,?_⟩
    rintro ⟨r,j⟩ _ adj ne
    rcases classify adj with ⟨e,near⟩ | ⟨e,v⟩
    · subst r
      have diff : j ≠ c := fun h => ne (by rw [h])
      exact False.elim ((arm.other j near diff).1 onSide)
    · subst j
      obtain ⟨col,mark,eq⟩ := aboveBelow lo hi v arm
      exact eq onSide ▸ mark

theorem missing (A : Pattern p q) (h : (rect 18 3).minimal (u++p::s)) :
    ∃ α, ∀ x, ¬ Placed (new u s p q) x α := by
  obtain ⟨α,absent⟩ := ColourRun.missing h
  refine ⟨α,?_⟩
  rintro ⟨r,j⟩ ⟨l,loc,mark⟩
  simp only at loc mark
  by_cases mid : r = u.length+1
  · subst r
    simp [new] at loc
    subst l
    obtain ⟨k,e⟩ := cols j
    rcases e with e | e | e <;> subst j
    · rw [A.ql] at mark
      exact absent (u.length,R k) ⟨p,by simp,(A.pr k).trans mark⟩
    · rw [A.qc] at mark
      contradiction
    · rw [A.qr] at mark
      exact absent (u.length,L k) ⟨p,by simp,(A.pl k).trans mark⟩
  · exact absent (back u.length r,j) ⟨l,(rowEq u s p q r mid).symm.trans loc,mark⟩

theorem releaseArm {d : Fin 4} {t : Nat} {k : Pos}
    (h : (rect 18 3).minimal (u++p::s)) (around : Surround u s A)
    (many : 2 < countWord (u++p::s)) (no : ¬ (rect 18 3).can (new u s p q))
    (pin : Placed (new u s p q) (t,i) d) (lo : u.length ≤ t) (hi : t ≤ u.length+2)
    (arm : Arm u s p q i (C k) a b) :
    ∃ f, Good (new u s p q) (t,i) f := by
  obtain ⟨g,ok⟩ := original h arm many
  obtain ⟨z,step⟩ := partialEdge A (fun j => g (u.length,j))
    (fun j col e => ok.pin (u.length,j) col ⟨p,by simp,e⟩)
  have outside := grow ok z step
  have adj : Touch (t,C k) (t,i) := by
    rcases arm.close with e | e
    · exact .inr (.inr ⟨rfl,e⟩)
    · exact .inl (.inr ⟨rfl,e⟩)
  obtain ⟨α,absent⟩ := missing A h
  obtain ⟨spare,legal⟩ := room around lo hi arm pin absent
  obtain ⟨f,witness,_⟩ := release no outside (centre around k) lo hi adj pin legal
  exact ⟨f,witness⟩

/-- All 36 pin releases in the inserted three-row block. The two
old endpoints are also treated here, since each acquires a neighbour. -/
theorem internal (h : (rect 18 3).minimal (u++p::s)) (around : Surround u s A)
    (many : 2 < countWord (u++p::s)) (no : ¬ (rect 18 3).can (u++p::q::p::s)) :
    ∀ x d, Placed (u++p::q::p::s) x d → u.length ≤ x.1 → x.1 ≤ u.length+2 →
      ∃ f, Good (u++p::q::p::s) x f := by
  rintro ⟨t,j⟩ d pin lo hi
  simp only at lo hi
  obtain ⟨k,e⟩ := cols j
  rcases e with e | e | e <;> subst j
  · exact releaseArm h around many no pin lo hi (armL around k)
  · exact False.elim ((centre around k t lo hi).1.2 ⟨d,pin⟩)
  · exact releaseArm h around many no pin lo hi (armR around k)

/-- All releases, internal and external, stated on the real grid. -/
theorem minimal (h : (rect 18 3).minimal (u++p::s)) (around : Surround u s A)
    (many : 2 < countWord (u++p::s)) (no : ¬ (rect 18 3).can (u++p::q::p::s))
    (palette : (rect 18 3).budget ((rect 18 3).seen (u++p::q::p::s)))
    (outside : ∀ x d, Placed (u++p::q::p::s) x d →
      (x.1 < u.length ∨ u.length+2 < x.1) → ∃ f, Good (u++p::q::p::s) x f) :
    (rect 18 3).minimal (u++p::q::p::s) := by
  refine BandRelease.minimal palette no ?_
  intro x d pin
  by_cases on : u.length ≤ x.1 ∧ x.1 ≤ u.length+2
  · exact internal h around many no x d pin on.1 on.2
  · exact outside x d pin (by omega)


/-- External releases preserve all actual exterior colours, including
the released pin if it is immediately next to a replaced row. -/
theorem external (A : Pattern p q) (h : (rect 18 3).minimal (u++p::s)) :
    ∀ x d, Placed (u++p::q::p::s) x d →
      (x.1 < u.length ∨ u.length+2 < x.1) → ∃ f, Good (u++p::q::p::s) x f := by
  rintro ⟨t,i⟩ d ⟨r,loc,mark⟩ away
  simp only at loc mark away
  have nr : t ≠ u.length+1 := by omega
  have pin : Placed (u++p::s) (back u.length t,i) d :=
    ⟨r,(rowEq u s p q t nr).symm.trans loc,mark⟩
  obtain ⟨g,ok,_⟩ := changed h pin
  have notHere : u.length ≠ back u.length t := by
    unfold back; split <;> omega
  obtain ⟨z,step⟩ := partialEdge A (fun k => g (u.length,k))
    (fun k col e => ok.pin (u.length,k) col ⟨p,by simp,e⟩ (by simp [notHere]))
  obtain ⟨b,e⟩ := shape (u := u) (p := p) (s := s) (g := g)
    (E := fun _ => True) (F := fun _ => True) z step
    (fun a b x y _ _ => ok.edge a b x y) ok.border (fun _ _ _ _ => trivial)
  refine ⟨inflate u.length g z,?_,fun a b x y => e a b x y trivial trivial,b⟩
  rintro ⟨v,k⟩ col ⟨row,find,val⟩ ne
  simp only [inflate,ne_eq,Prod.mk.injEq] at find val ne ⊢
  split
  · rename_i eq
    subst v
    simp at find
    subst row
    exact step.2.2.2 k col val
  · rename_i nm
    apply ok.pin (back u.length v,k) col ⟨row,(rowEq u s p q v nm).symm.trans find,val⟩
    simp only [ne_eq,Prod.mk.injEq,back]
    split <;> split <;> omega

/-- Internal and external witnesses together establish minimality on the
new board, given non-extendability and its three-colour budget. -/
theorem combine (h : (rect 18 3).minimal (u++p::s)) (around : Surround u s A)
    (many : 2 < countWord (u++p::s)) (no : ¬ (rect 18 3).can (u++p::q::p::s))
    (palette : (rect 18 3).budget ((rect 18 3).seen (u++p::q::p::s))) :
    (rect 18 3).minimal (u++p::q::p::s) :=
  minimal h around many no palette (external A h)

end Strip.BandInsert
