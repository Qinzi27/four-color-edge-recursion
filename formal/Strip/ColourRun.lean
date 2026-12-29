import Strip.StandardRun
import Strip.Label

/-!
# The coloured word of a clean interval

Rows y and y+m-1 are retained. Their centre cells may be prescribed.
All rows strictly between them give letters. At a tree centre, the
colour of a vertical edge is the neighbour's colour in the witness
omitting that centre. Thus an edge into a prescribed terminal is read
with its prescribed colour. This convention only describes the word
before editing and does not fix the terminal colour after a release.
-/

namespace Strip.ColourRun

open Grid Prune Cells Cost Core Incidence RowLedger StandardRun

set_option maxHeartbeats 1200000

variable {n y m t : Nat} {w : List (Pins n)} {T P F : List (Cell n)}
  {p q : Cell n} {i j c : Fin n}

structure Colours (w : List (Pins n)) (T : List (Cell n)) where
  alpha : Fin 4
  unused : ∀ p, ¬ Placed w p alpha
  letter : Cell n → Fin 4
  proper : Paint w [] letter
  edge : Cell n → Cell n → Fin 4
  omitted : ∀ p, p ∈ T → Paint w (T.erase p) (edge p)
  symm : ∀ p q, p ∈ T → q ∈ T → Touch p q → edge p q = edge q p

theorem missing (h : (rect n 3).minimal w) : ∃ a, ∀ p, ¬ Placed w p a := by
  obtain ⟨palette,len,all⟩ := h.1
  apply Classical.byContradiction
  intro no
  have sub (a : Fin 4) (_ : a ∈ [0,1,2,3]) : a ∈ palette := by
    apply Classical.byContradiction
    intro away
    apply no
    refine ⟨a,?_⟩
    rintro p ⟨r,hr,col⟩
    exact away (all a ⟨r,List.mem_of_getElem? hr,p.2,col⟩)
  have bound := Degree.card_le (s := [0,1,2,3]) (by decide) sub
  change 4 ≤ palette.length at bound
  omega

theorem obtainColours (h : (rect n 3).minimal w) (lay : Layout w T P F)
    (many : 2 < countWord w) : Nonempty (Colours w T) := by
  obtain ⟨a,unused⟩ := missing h
  obtain ⟨g,ok⟩ := Cost.start h lay.np lay.marks (lay.count.symm ▸ many)
  obtain ⟨e,omitted,symm,_⟩ := Label.labels lay.core
  exact ⟨⟨a,unused,g,ok,e,omitted,symm⟩⟩

structure Band (w : List (Pins n)) (T : List (Cell n)) (y m : Nat) : Prop where
  minimal : (rect n 3).minimal w
  core : Critical w T
  long : 3 ≤ m
  run : Run w T y m
  std : ∀ t, y < t → t+1 < y+m → Standard n (X T t)

theorem band18 {w : List (Pins 18)} {T P F : List (Cell 18)}
    (h : (rect 18 3).minimal w) (lay : Layout w T P F) (many : 72 < countWord w)
    (run : Run w T y m) (long : 6 ≤ m) : Band w T y m :=
  ⟨h,lay.core,by omega,run,run18 lay many run long⟩

theorem band15 {w : List (Pins 15)} {T P F : List (Cell 15)}
    (h : (rect 15 3).minimal w) (lay : Layout w T P F) (many : 60 < countWord w)
    (run : Run w T y m) (long : 5 ≤ m) : Band w T y m :=
  ⟨h,lay.core,by omega,run,run15 lay many run long⟩

def Inner (y m t : Nat) : Prop := y < t ∧ t+1 < y+m

structure Group (n : Nat) where
  l : Fin n
  c : Fin n
  r : Fin n
  first : l.val+1 = c.val
  next : c.val+1 = r.val
  centre : c.val%3 = 1

variable (B : Band w T y m) (C : Colours w T) (G : Group n)

theorem placed (C : Colours w T) (hp : Marked w p) : Placed w p (C.letter p) := by
  obtain ⟨k,h⟩ := hp
  rw [C.proper.pin p k h]
  exact h

theorem avoid (C : Colours w T) (hp : Marked w p) : C.letter p ≠ C.alpha := by
  intro eq
  exact C.unused p (eq ▸ placed C hp)

private theorem hor (t : Nat) (h : i.val+1 = j.val) : Touch (t,i) (t,j) :=
  .inl (.inr ⟨rfl,h⟩)

private theorem vert (t : Nat) (i : Fin n) : Touch (t,i) (t+1,i) :=
  .inl (.inl ⟨rfl,rfl⟩)

include B in
theorem tree (inside : Inner y m t) : (t,G.c) ∈ T := by
  have e := B.std t inside.1 inside.2 (G.c.val+1) (by omega) (by omega)
  rw [if_pos (by have := G.centre; omega)] at e
  exact (present B.core.nd t G.c).mp e

include B in
theorem pin (lo : y ≤ t) (hi : t < y+m) (absent : (t,i) ∉ T) : Marked w (t,i) := by
  have one := (clean (B.run.2 t lo hi) i).2 absent
  have real : t < w.length := Nat.lt_of_lt_of_le hi B.run.1
  apply Classical.byContradiction
  intro no
  have none := unsupported B.core ⟨⟨w[t],List.getElem?_eq_getElem real⟩,no⟩ absent
  omega

include B in
theorem insideRow (lo : y ≤ t) (hi : t < y+m) (i : Fin n) :
    Inside w T (t,i) := by
  by_cases h : (t,i) ∈ T
  · exact .inr h
  · exact .inl (pin B lo hi h)

include B in
private theorem flanksAt (inside : Inner y m t) :
    (t,G.l) ∉ T ∧ (t,G.r) ∉ T := by
  have a := G.first
  have b := G.next
  have c := G.centre
  have absent (i : Fin n) (ne : i.val%3 ≠ 1) : (t,i) ∉ T := by
    rw [← present B.core.nd t i,B.std t inside.1 inside.2 _ (by omega) (by omega),
      if_neg (by omega)]
    decide
  exact ⟨absent _ (by omega),absent _ (by omega)⟩

include B in
private theorem beside {s : Nat} (inside : Inner y m s)
    (lo : y ≤ t) (hi : t < y+m) (adj : t+1 = s ∨ s+1 = t)
    (nt : (s,i) ∉ T) (step : Touch (s,i) (s,G.c)) : Marked w (t,i) := by
  apply pin B lo hi
  intro mem
  have dist : s ≠ t := by omega
  have nd : [(s,G.c),(t,i)].Nodup := by simp [dist]
  have vertical : Touch (s,i) (t,i) := by
    rcases adj with e | e
    · exact .inr (.inl ⟨e,rfl⟩)
    · exact .inl (.inl ⟨e,rfl⟩)
  have two : 2 ≤ TreeCount.degree T (s,i) := by
    apply Degree.card_le nd
    intro p hp
    rcases List.mem_cons.mp hp with e | hs
    · subst p
      exact List.mem_filter.mpr ⟨tree B G inside,(TreeCount.adjacent_iff _ _).mpr step⟩
    · rw [List.mem_singleton.mp hs]
      exact List.mem_filter.mpr ⟨mem,(TreeCount.adjacent_iff _ _).mpr vertical⟩
  unfold Inner at inside
  have one := (clean (B.run.2 s (by omega) (by omega)) i).2 nt
  omega

include B in
/-- Both letter columns stay prescribed in the two retained rows. -/
theorem flanks (lo : y ≤ t) (hi : t < y+m) :
    Marked w (t,G.l) ∧ Marked w (t,G.r) := by
  by_cases inside : Inner y m t
  · obtain ⟨l,r⟩ := flanksAt B G inside
    exact ⟨pin B lo hi l,pin B lo hi r⟩
  have long := B.long
  obtain ⟨s,inner,adj⟩ : ∃ s, Inner y m s ∧ (t+1=s ∨ s+1=t) := by
    unfold Inner at *
    by_cases first : t = y
    · exact ⟨t+1,by omega,by omega⟩
    · exact ⟨t-1,by omega,by omega⟩
  obtain ⟨l,r⟩ := flanksAt B G inner
  exact ⟨beside B G inner lo hi adj l (hor _ G.first),
    beside B G inner lo hi adj r (Core.flip (hor _ G.next))⟩

def left (C : Colours w T) (G : Group n) (t : Nat) := C.letter (t,G.l)
def right (C : Colours w T) (G : Group n) (t : Nat) := C.letter (t,G.r)
def up (C : Colours w T) (G : Group n) (t : Nat) := C.edge (t,G.c) (t-1,G.c)
def down (C : Colours w T) (G : Group n) (t : Nat) := C.edge (t,G.c) (t+1,G.c)

def Four (a b u d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ u ∧ a ≠ d ∧ b ≠ u ∧ b ≠ d ∧ u ≠ d

private theorem equalFourth {a b c u v : Fin 4}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c)
    (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) : u = v := by omega

include B in
private theorem labels (inside : Inner y m t) :
    C.edge (t,G.c) (t,G.l) = left C G t ∧
    C.edge (t,G.c) (t,G.r) = right C G t := by
  have h := C.omitted _ (tree B G inside)
  obtain ⟨hl,hr⟩ := flanks B G (t := t) (by exact Nat.le_of_lt inside.1)
    (by exact Nat.lt_of_succ_lt inside.2)
  exact ⟨h.pin _ _ (placed C hl),h.pin _ _ (placed C hr)⟩

include B in
theorem four (inside : Inner y m t) :
    Four (left C G t) (right C G t) (up C G t) (down C G t) := by
  have ht := tree B G inside
  have d := C.omitted _ ht
  obtain ⟨l,r⟩ := labels B C G inside
  unfold Inner at inside
  have a := G.first
  have b := G.next
  have A := Core.flip (hor t a)
  have D := hor t b
  have U : Touch (t,G.c) (t-1,G.c) := .inr (.inl ⟨by simp only; omega,rfl⟩)
  have V := vert t G.c
  have real {p : Cell n} (h : Touch (t,G.c) p) (lo : y ≤ p.1) (hi : p.1 < y+m) :
      Inside w (T.erase (t,G.c)) p :=
    (Core.other B.core ht p).mpr ⟨insideRow B lo hi p.2,Ne.symm (apart h)⟩
  have leftOK := real A (by simp only; omega) (by simp only; omega)
  have rightOK := real D (by simp only; omega) (by simp only; omega)
  have upOK := real U (by simp only; omega) (by simp only; omega)
  have downOK := real V (by simp only; omega) (by simp only; omega)
  rw [← l,← r]
  unfold Four up down
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e
    have h := Tight.distinct B.core ht d leftOK rightOK A D e
    simp only [Prod.mk.injEq] at h
    omega
  · intro e
    have h := Tight.distinct B.core ht d leftOK upOK A U e
    simp only [Prod.mk.injEq] at h
    omega
  · intro e
    have h := Tight.distinct B.core ht d leftOK downOK A V e
    simp only [Prod.mk.injEq] at h
    omega
  · intro e
    have h := Tight.distinct B.core ht d rightOK upOK D U e
    simp only [Prod.mk.injEq] at h
    omega
  · intro e
    have h := Tight.distinct B.core ht d rightOK downOK D V e
    simp only [Prod.mk.injEq] at h
    omega
  · intro e
    have h := Tight.distinct B.core ht d upOK downOK U V e
    simp only [Prod.mk.injEq] at h
    omega

include B in
theorem off (inside : Inner y m t) :
    left C G t ≠ C.alpha ∧ right C G t ≠ C.alpha := by
  obtain ⟨l,r⟩ := flanks B G (t := t) (Nat.le_of_lt inside.1) (Nat.lt_of_succ_lt inside.2)
  exact ⟨avoid C l,avoid C r⟩

include B in
theorem alternating (inside : Inner y m t) :
    up C G t = C.alpha ↔ down C G t ≠ C.alpha := by
  obtain ⟨ab,au,ad,bu,bd,ud⟩ := four B C G inside
  obtain ⟨ax,bx⟩ := off B C G inside
  constructor
  · intro e f
    exact ud (e.trans f.symm)
  · intro dx
    exact equalFourth ab ad bd (Ne.symm au) (Ne.symm bu) ud
      (Ne.symm ax) (Ne.symm bx) (Ne.symm dx)

include B in
theorem joint (one : Inner y m t) (two : Inner y m (t+1)) :
    down C G t = up C G (t+1) :=
  C.symm _ _ (tree B G one) (tree B G two) (vert _ _)

include B in
theorem phase (one : Inner y m t) (two : Inner y m (t+1)) :
    down C G t = C.alpha ↔ down C G (t+1) ≠ C.alpha := by
  rw [joint B C G one two]
  exact alternating B C G two

include B in
theorem along (lo : y ≤ t) (hi : t+1 < y+m) :
    left C G t ≠ left C G (t+1) ∧ right C G t ≠ right C G (t+1) := by
  obtain ⟨a,b⟩ := flanks B G (t := t) lo (by omega)
  obtain ⟨u,v⟩ := flanks B G (t := t+1) (by omega) hi
  exact ⟨C.proper.edge _ _ (.inl a) (.inl u) (vert _ _),
    C.proper.edge _ _ (.inl b) (.inl v) (vert _ _)⟩

include B in
theorem across (H : Group n) (consecutive : G.r.val+1 = H.l.val)
    (lo : y ≤ t) (hi : t < y+m) : right C G t ≠ left C H t :=
  C.proper.edge _ _ (.inl (flanks B G lo hi).2) (.inl (flanks B H lo hi).1)
    (hor t consecutive)

def Swaps (C : Colours w T) (G : Group n) (t : Nat) : Prop :=
  left C G t = right C G (t+1) ∧ right C G t = left C G (t+1)

include B in
theorem freeze (one : Inner y m t) (two : Inner y m (t+1))
    (closed : down C G t ≠ C.alpha) : Swaps C G t := by
  obtain ⟨_,_,ad,_,bd,_⟩ := four B C G one
  obtain ⟨_,au,_,bu,_,_⟩ := four B C G two
  rw [← joint B C G one two] at au bu
  obtain ⟨ax,bx⟩ := off B C G one
  obtain ⟨cx,dx⟩ := off B C G two
  have d := four B C G one
  obtain ⟨ac,be⟩ := along B C G (Nat.le_of_lt one.1) one.2
  exact ⟨equalFourth closed bd.symm bx.symm ad ax d.1 bu dx be.symm,
    equalFourth closed ad.symm ax.symm bd bx d.1.symm au cx ac.symm⟩

include B in
/-- Omit the centre at t. In the neighbouring row s, the centre
and the flank have different colours even if the former is a pin. -/
private theorem otherRow {s : Nat} (inside : Inner y m t)
    (lo : y ≤ s) (hi : s < y+m) (adj : Touch (t,G.c) (s,G.c))
    (arm : Touch (s,i) (s,G.c)) (pin : Marked w (s,i)) :
    C.letter (s,i) ≠ C.edge (t,G.c) (s,G.c) := by
  have ht := tree B G inside
  have d := C.omitted _ ht
  have here := (Core.other B.core ht _).mpr
    ⟨insideRow B lo hi G.c,Ne.symm (apart adj)⟩
  have h := d.edge _ _ (.inl pin) here arm
  rw [d.pin _ _ (placed C pin)] at h
  exact h

include B in
private theorem reflect (inside : Inner y m t)
    (enclosed : i.val = 0 ∨ i.val+1 = n)
    (arm : ∀ r, Touch (r,i) (r,G.c))
    (mark : ∀ r, y ≤ r → r < y+m → Marked w (r,i))
    {b : Fin 4} (bx : b ≠ C.alpha)
    (col : Four (C.letter (t,i)) b (up C G t) (down C G t)) :
    C.letter (t-1,i) = b ∧ C.letter (t+1,i) = b := by
  have lo := inside.1
  have hi := inside.2
  have near : Touch (t,i) (t-1,i) := .inr (.inl ⟨by simp only; omega,rfl⟩)
  have mid := mark t (by omega) (by omega)
  have pre := mark (t-1) (by omega) (by omega)
  have post := mark (t+1) (by omega) (by omega)
  have xa := C.proper.edge _ _ (.inl mid) (.inl pre) near
  have xb := C.proper.edge _ _ (.inl mid) (.inl post) (vert _ _)
  have rim (s : Nat) : Border w (s,i) := .inr (.inr enclosed)
  have same := Prune.frame B.minimal (placed C mid) (placed C pre) (placed C post)
    near (vert _ _) (rim t) xa xb (C.proper.border _ (.inl mid) (rim _))
    (C.proper.border _ (.inl pre) (rim _)) (C.proper.border _ (.inl post) (rim _))
  obtain ⟨ab,au,ad,bu,bd,ud⟩ := col
  by_cases openUp : up C G t = C.alpha
  · have closed : down C G t ≠ C.alpha := fun e => ud (openUp.trans e.symm)
    have avoidDown := otherRow B C G inside (by omega) (by omega) (vert t G.c)
      (arm _) post
    have eq := equalFourth (avoid C mid) ad closed.symm xb.symm (avoid C post)
      avoidDown ab.symm bx bd
    exact ⟨same.trans eq,eq⟩
  · have prev : Touch (t,G.c) (t-1,G.c) := .inr (.inl ⟨by simp only; omega,rfl⟩)
    have avoidUp := otherRow B C G inside (by omega) (by omega) prev (arm _) pre
    have eq := equalFourth (avoid C mid) au (Ne.symm openUp) xa.symm (avoid C pre)
      avoidUp ab.symm bx bu
    exact ⟨eq,same.symm.trans eq⟩

include B in
theorem leftFrame (inside : Inner y m t) (side : G.l.val = 0) :
    left C G (t-1) = right C G t ∧ left C G (t+1) = right C G t :=
  reflect B C G inside (.inl side) (fun r => hor r G.first)
    (fun _ lo hi => (flanks B G lo hi).1) (off B C G inside).2 (four B C G inside)

include B in
theorem rightFrame (inside : Inner y m t) (side : G.r.val+1 = n) :
    right C G (t-1) = left C G t ∧ right C G (t+1) = left C G t := by
  obtain ⟨ab,au,ad,bu,bd,ud⟩ := four B C G inside
  exact reflect B C G inside (.inr side) (fun r => Core.flip (hor r G.next))
    (fun _ lo hi => (flanks B G lo hi).2) (off B C G inside).1
    ⟨ab.symm,bu,bd,au,ad,ud⟩

include B in
theorem sides (one : Inner y m t) (two : Inner y m (t+1))
    (side : G.l.val = 0 ∨ G.r.val+1 = n) : Swaps C G t := by
  rcases side with l | r
  · exact ⟨(leftFrame B C G two l).1,(leftFrame B C G one l).2.symm⟩
  · exact ⟨(rightFrame B C G one r).2.symm,(rightFrame B C G two r).1⟩

include B in
/-- Before any edit, a marked terminal is read as its own pin colour. -/
theorem terminal {s : Nat} {a : Fin 4} (inside : Inner y m t)
    (mark : Placed w (s,G.c) a) : C.edge (t,G.c) (s,G.c) = a ∧ a ≠ C.alpha := by
  refine ⟨(C.omitted _ (tree B G inside)).pin _ _ mark,?_⟩
  rintro eq
  exact C.unused _ (eq ▸ mark)

def triple (k : Nat) (i : Fin k) : Group (3*k) where
  l := ⟨3*i.val,by omega⟩
  c := ⟨3*i.val+1,by omega⟩
  r := ⟨3*i.val+2,by omega⟩
  first := rfl
  next := rfl
  centre := by simp only; omega

/-- Rows use zero-based absolute indices. There are m-2 rows of
ordered pairs, with m-3 transitions. The sides of the retained rows
also participate in frame alternation, but those rows are not words. -/
structure Word {k : Nat} {v : List (Pins (3*k))} {S : List (Cell (3*k))}
    (D : Colours v S) (y m : Nat) : Prop where
  actual : ∀ t, y ≤ t → t < y+m → ∀ i : Fin k,
    Placed v (t,(triple k i).l) (left D (triple k i) t) ∧
    Placed v (t,(triple k i).r) (right D (triple k i) t)
  distinct : ∀ t, Inner y m t → ∀ i : Fin k,
    Four (left D (triple k i) t) (right D (triple k i) t)
      (up D (triple k i) t) (down D (triple k i) t)
  across : ∀ t, Inner y m t → ∀ i j : Fin k, i.val+1 = j.val →
    right D (triple k i) t ≠ left D (triple k j) t
  along : ∀ t, y ≤ t → t+1 < y+m → ∀ i : Fin k,
    left D (triple k i) t ≠ left D (triple k i) (t+1) ∧
    right D (triple k i) t ≠ right D (triple k i) (t+1)
  alternate : ∀ t, Inner y m t → ∀ i : Fin k,
    up D (triple k i) t = D.alpha ↔ down D (triple k i) t ≠ D.alpha
  join : ∀ t, Inner y m t → Inner y m (t+1) → ∀ i : Fin k,
    down D (triple k i) t = up D (triple k i) (t+1)
  freeze : ∀ t, Inner y m t → Inner y m (t+1) → ∀ i : Fin k,
    down D (triple k i) t ≠ D.alpha → Swaps D (triple k i) t
  sides : ∀ t, Inner y m t → Inner y m (t+1) → ∀ i : Fin k,
    (i.val = 0 ∨ i.val+1 = k) → Swaps D (triple k i) t

theorem word {k : Nat} {v : List (Pins (3*k))} {S : List (Cell (3*k))}
    (B : Band v S y m) (D : Colours v S) : Word D y m := by
  refine ⟨?_,fun _ h i => four B D (triple k i) h,?_,
    fun _ lo hi i => along B D (triple k i) lo hi,
    fun _ h i => alternating B D (triple k i) h,
    fun _ a b i => joint B D (triple k i) a b,
    fun _ a b i => freeze B D (triple k i) a b,?_⟩
  · intro t lo hi i
    obtain ⟨p,q⟩ := flanks B (triple k i) lo hi
    exact ⟨placed D p,placed D q⟩
  · intro t h i j e
    exact across B D (triple k i) (triple k j) (by simp only [triple]; omega)
      (Nat.le_of_lt h.1) (Nat.lt_of_succ_lt h.2)
  · intro t a b i side
    exact sides B D (triple k i) a b (by simp only [triple]; omega)

theorem extract18 {w : List (Pins 18)} {T P F : List (Cell 18)}
    (h : (rect 18 3).minimal w) (lay : Layout w T P F) (many : 72 < countWord w)
    (run : Run w T y m) (long : 6 ≤ m) :
    ∃ C : Colours w T, Word (k := 6) C y m := by
  obtain ⟨C⟩ := obtainColours h lay (by omega)
  exact ⟨C,word (k := 6) (band18 h lay many run long) C⟩

theorem extract15 {w : List (Pins 15)} {T P F : List (Cell 15)}
    (h : (rect 15 3).minimal w) (lay : Layout w T P F) (many : 60 < countWord w)
    (run : Run w T y m) (long : 5 ≤ m) :
    ∃ C : Colours w T, Word (k := 5) C y m := by
  obtain ⟨C⟩ := obtainColours h lay (by omega)
  exact ⟨C,word (k := 5) (band15 h lay many run long) C⟩

end Strip.ColourRun
