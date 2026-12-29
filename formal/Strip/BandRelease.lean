import Strip.ColourRun

/-!
# Releasing a horizontal pin beside an edited centre path

Suppose the edited board is impossible and there is a colouring with
one entire centre path omitted. Colour from the two ends toward the
centre adjacent to the desired pin. At each step one neighbour is still
missing, so three other neighbours can forbid at most three colours.
At the last centre ignore the edge to the pin. The chosen colour must
equal the prescribed colour of that pin, or the full board would be
possible. Recolouring the pin now gives its release witness.

This uses neither an orientation of the edited tree nor any claim that
the terminal colours are prescribed. The input colouring outside the
path remains an explicit hypothesis.
-/

namespace Strip.BandRelease

open Grid Prune Cells Core

set_option maxHeartbeats 1200000

variable {n j a b t : Nat} {w : List (Pins n)} {c : Fin n}
  {p q x : Cell n} {g : Cell n → Fin 4} {k z : Fin 4}

/-- The omitted centres occupy the closed interval [a,b]. -/
def Line (c : Fin n) (a b : Nat) (p : Cell n) : Prop :=
  a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = c

structure Outside (w : List (Pins n)) (c : Fin n) (a b : Nat)
    (g : Cell n → Fin 4) : Prop where
  pin : ∀ q k, Placed w q k → g q = k
  border : ∀ q, Here w q → Border w q → g q ≠ 1
  edge : ∀ q r, Here w q → Here w r → ¬ Line c a b q → ¬ Line c a b r →
    Touch q r → g q ≠ g r

def Clear (w : List (Pins n)) (c : Fin n) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i ≤ b → Free w (i,c) ∧ ¬ Border w (i,c)

private def change (g : Cell n → Fin 4) (x : Cell n) (z : Fin 4) :=
  fun q => if q = x then z else g q

private theorem keep (g : Cell n → Fin 4) (z : Fin 4) (ne : p ≠ x) :
    change g x z p = g p := if_neg ne

private theorem atPoint (g : Cell n → Fin 4) (x : Cell n) (z : Fin 4) :
    change g x z x = z := if_pos rfl

private theorem available (g : Cell n → Fin 4) (adj : Touch x p) :
    ∃ z : Fin 4, ∀ q, Touch x q → q ≠ p → z ≠ g q := by
  obtain ⟨l,len,incl⟩ := Degree.neighbors x
  obtain ⟨r,size,rest⟩ := Degree.omit_one (incl p adj)
  apply Classical.byContradiction
  intro no
  have all (v : Fin 4) (_ : v ∈ [0,1,2,3]) : v ∈ r.map g := by
    apply Classical.byContradiction
    intro absent
    apply no
    refine ⟨v,?_⟩
    intro q step ne eq
    exact absent (List.mem_map.mpr ⟨q,rest q ne (incl q step),eq.symm⟩)
  have bound := Degree.card_le (s := [0,1,2,3]) (by decide) all
  change 4 ≤ (r.map g).length at bound
  rw [List.length_map] at bound
  omega

/-- Extend across one endpoint, keeping its next neighbour absent. -/
private theorem extend {a' b' : Nat} (ok : Outside w c a b g)
    (free : Free w x) (inner : ¬ Border w x) (adj : Touch x p)
    (miss : Line c a' b' p)
    (other : ∀ q, ¬ Line c a' b' q → q ≠ x → ¬ Line c a b q) :
    ∃ h, Outside w c a' b' h ∧ ∀ q, q ≠ x → h q = g q := by
  obtain ⟨col,avail⟩ := available g adj
  refine ⟨change g x col,?_,fun _ ne => keep _ _ ne⟩
  have safe (q : Cell n) (old : ¬ Line c a' b' q) (step : Touch x q) :
      change g x col x ≠ change g x col q := by
    rw [atPoint,keep _ _ (apart (flip step))]
    exact avail q step (fun e => old (e.symm ▸ miss))
  constructor
  · intro q d pin
    have ne : q ≠ x := fun e => free.2 ⟨d,e ▸ pin⟩
    exact (keep _ _ ne).trans (ok.pin q d pin)
  · intro q h side
    rw [keep _ _ (show q ≠ x from fun e => inner (e ▸ side))]
    exact ok.border q h side
  · intro q r hq hr oq or' step
    by_cases qx : q = x
    · subst q
      exact safe r or' step
    by_cases rx : r = x
    · subst r
      exact Ne.symm (safe q oq (flip step))
    rw [keep _ _ qx,keep _ _ rx]
    exact ok.edge q r hq hr (other q oq qx) (other r or' rx) step

private theorem reduce (ok : Outside w c a b g) (clear : Clear w c a b)
    (lo : a ≤ t) (hi : t ≤ b) :
    ∃ h, Outside w c t t h ∧ ∀ q, ¬ Line c a b q → h q = g q := by
  induction d : b-a using Nat.strongRecOn generalizing a b g with
  | ind d ih =>
    by_cases first : a < t
    · obtain ⟨free,inner⟩ := clear a (by omega) (by omega)
      have adj : Touch (a,c) (a+1,c) := .inl (.inl ⟨rfl,rfl⟩)
      have miss : Line c (a+1) b (a+1,c) := ⟨by simp,by simp only; omega,rfl⟩
      obtain ⟨u,valid,same⟩ := extend ok free inner adj miss (by
        intro q keep ne
        unfold Line at *
        intro old
        apply ne
        exact Prod.ext (by simp only; omega) old.2.2)
      have trim : Clear w c (a+1) b := fun i l h => clear i (by omega) h
      obtain ⟨v,done,match'⟩ := ih (b-(a+1)) (by omega) valid trim (by omega) hi rfl
      refine ⟨v,done,?_⟩
      intro q away
      have outside : ¬ Line c (a+1) b q := by unfold Line at *; omega
      have ne : q ≠ (a,c) := by rintro rfl; apply away; exact ⟨by simp,by simp only; omega,rfl⟩
      exact (match' q outside).trans (same q ne)
    by_cases last : t < b
    · obtain ⟨free,inner⟩ := clear b (by omega) (by omega)
      have adj : Touch (b,c) (b-1,c) := .inr (.inl ⟨by simp only; omega,rfl⟩)
      have miss : Line c a (b-1) (b-1,c) := ⟨by simp only; omega,by simp,rfl⟩
      obtain ⟨u,valid,same⟩ := extend ok free inner adj miss (by
        intro q keep ne
        unfold Line at *
        intro old
        apply ne
        exact Prod.ext (by simp only; omega) old.2.2)
      have trim : Clear w c a (b-1) := fun i l h => clear i l (by omega)
      obtain ⟨v,done,match'⟩ := ih (b-1-a) (by omega) valid trim lo (by omega) rfl
      refine ⟨v,done,?_⟩
      intro q away
      have outside : ¬ Line c a (b-1) q := by unfold Line at *; omega
      have ne : q ≠ (b,c) := by rintro rfl; apply away; exact ⟨by simp only; omega,by simp,rfl⟩
      exact (match' q outside).trans (same q ne)
    rw [show a=t by omega,show b=t by omega] at ok
    exact ⟨g,ok,fun _ _ => rfl⟩

private theorem outside_single (ne : p ≠ (t,c)) : ¬ Line c t t p := by
  rintro ⟨l,h,e⟩
  exact ne (Prod.ext (by simp only; omega) e)

private structure Broken (w : List (Pins n)) (x p : Cell n) (g : Cell n → Fin 4) : Prop where
  pin : ∀ q k, Placed w q k → g q = k
  border : ∀ q, Here w q → Border w q → g q ≠ 1
  edge : ∀ q r, Here w q → Here w r → Touch q r → g q = g r →
    (q = x ∧ r = p) ∨ (q = p ∧ r = x)

private theorem last (ok : Outside w c t t g)
    (free : Free w (t,c)) (inner : ¬ Border w (t,c)) (adj : Touch (t,c) p) :
    ∃ h, Broken w (t,c) p h ∧ ∀ q, q ≠ (t,c) → h q = g q := by
  obtain ⟨col,avail⟩ := available g adj
  refine ⟨change g (t,c) col,?_,fun _ ne => keep _ _ ne⟩
  have only (q : Cell n) (step : Touch (t,c) q)
      (same : change g (t,c) col (t,c) = change g (t,c) col q) : q = p := by
    rw [atPoint,keep _ _ (apart (flip step))] at same
    exact Classical.byContradiction (fun ne => avail q step ne same)
  constructor
  · intro q d pin
    have ne : q ≠ (t,c) := fun e => free.2 ⟨d,e ▸ pin⟩
    exact (keep _ _ ne).trans (ok.pin q d pin)
  · intro q h side
    rw [keep _ _ (show q ≠ (t,c) from fun e => inner (e ▸ side))]
    exact ok.border q h side
  · intro q r hq hr step eq
    by_cases qx : q = (t,c)
    · subst q
      exact .inl ⟨rfl,only r step eq⟩
    by_cases rx : r = (t,c)
    · subst r
      exact .inr ⟨only q (flip step) eq.symm,rfl⟩
    rw [keep _ _ qx,keep _ _ rx] at eq
    exact False.elim (ok.edge q r hq hr (outside_single qx) (outside_single rx) step eq)

private theorem forced (no : ¬ (rect n j).can w) (bad : Broken w x p g)
    (pin : Placed w p k) : g x = k := by
  by_cases eq : g x = k
  · exact eq
  · apply False.elim
    apply no
    apply Colouring.complete j g (Colouring.nonempty pin) bad.pin _ bad.border
    intro q r hq hr step same
    rcases bad.edge q r hq hr step same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq (same.trans (bad.pin _ _ pin))
    · exact eq (same.symm.trans (bad.pin _ _ pin))

/-- Any spare colour different from the old pin colour, the frame
(if present), and the three other neighbours suffices. -/
def Spare (w : List (Pins n)) (x p : Cell n) (k z : Fin 4) : Prop :=
  z ≠ k ∧ (Border w p → z ≠ 1) ∧
    ∀ q, Here w q → Touch p q → q ≠ x → ∃ d, Placed w q d ∧ z ≠ d

private theorem recolour (bad : Broken w x p g) (hit : g x = k)
    (room : Spare w x p k z) : Good w p (change g p z) := by
  have safe (q : Cell n) (hq : Here w q) (step : Touch p q) :
      change g p z p ≠ change g p z q := by
    rw [atPoint,keep _ _ (apart (flip step))]
    by_cases same : q = x
    · rw [same,hit]
      exact room.1
    obtain ⟨d,loc,ne⟩ := room.2.2 q hq step same
    rw [bad.pin q d loc]
    exact ne
  constructor
  · exact fun q d loc ne => (keep _ _ ne).trans (bad.pin q d loc)
  · intro q r hq hr step
    by_cases qp : q = p
    · subst q
      exact safe r hr step
    by_cases rp : r = p
    · subst r
      exact Ne.symm (safe q hq (flip step))
    rw [keep _ _ qp,keep _ _ rp]
    intro eq
    rcases bad.edge q r hq hr step eq with e | e
    · exact rp e.2
    · exact qp e.1
  · intro q hq side
    by_cases same : q = p
    · subst q
      rw [atPoint]
      exact room.2.1 side
    rw [keep _ _ same]
    exact bad.border q hq side

/-- Directly construct a release on the board with the edited path.
All colours outside the path and the released pin itself are retained. -/
theorem release (no : ¬ (rect n j).can w) (ok : Outside w c a b g)
    (clear : Clear w c a b) (lo : a ≤ t) (hi : t ≤ b) (adj : Touch (t,c) p)
    (pin : Placed w p k) (room : Spare w (t,c) p k z) :
    ∃ f, Good w p f ∧ f p = z ∧ f p ≠ k ∧ f (t,c) = k ∧
      ∀ q, q ≠ p → ¬ Line c a b q → f q = g q := by
  obtain ⟨u,h,orig⟩ := reduce ok clear lo hi
  obtain ⟨free,inner⟩ := clear t lo hi
  obtain ⟨v,broken,same⟩ := last h free inner adj
  have hit := forced no broken pin
  refine ⟨change v p z,recolour broken hit room,atPoint _ _ _,?_,?_,?_⟩
  · rw [atPoint]
    exact room.1
  · rw [keep _ _ (apart adj)]
    exact hit
  · intro q ne away
    have diff : q ≠ (t,c) := fun eq => away (eq.symm ▸ ⟨lo,hi,rfl⟩)
    rw [keep _ _ ne,same q diff,orig q away]

/-- A frame pin can use a remaining colour if all its non-central
neighbours have the same prescribed colour. Away from the frame use
any colour absent from the prescribed palette. -/
theorem spare {α : Fin 4} (missing : ∀ q, ¬ Placed w q α)
    (pin : Placed w p k)
    (sides : ∀ q, Here w q → Touch p q → q ≠ x → Marked w q)
    (rim : Border w p → ∃ d, ∀ q, Here w q → Touch p q → q ≠ x → Placed w q d) :
    ∃ z, Spare w x p k z := by
  by_cases onSide : Border w p
  · obtain ⟨d,seen⟩ := rim onSide
    have room : ∀ a b : Fin 4, ∃ u : Fin 4, u ≠ a ∧ u ≠ 1 ∧ u ≠ b := by decide
    obtain ⟨z,old,off,diff⟩ := room k d
    exact ⟨z,old,fun _ => off,fun q here adj ne => ⟨d,seen q here adj ne,diff⟩⟩
  · refine ⟨α,fun e => missing p (e.symm ▸ pin),fun h => False.elim (onSide h),?_⟩
    intro q here step ne
    obtain ⟨d,mark⟩ := sides q here step ne
    exact ⟨d,mark,fun e => missing q (e.symm ▸ mark)⟩

private theorem here_iff : Here w p ↔ p.1 < w.length := by
  constructor
  · rintro ⟨r,e⟩
    exact (List.getElem?_eq_some_iff.mp e).choose
  · intro lt
    exact ⟨_,List.getElem?_eq_getElem lt⟩

/-- Cell witnesses for every prescribed colour suffice to verify the
single-letter release clause of the original rectangle automaton. -/
theorem one {v : List (Pins n)} (del : (rect n j).one w v)
    (good : ∀ p k, Placed w p k → ∃ f, Good w p f) :
    (rect n j).can v := by
  obtain ⟨u,s,r,d,⟨i,col,pin,rest⟩,rfl,rfl⟩ := del
  have loc : Placed (u ++ r :: s) (u.length,i) col :=
    ⟨r,by simp,pin⟩
  obtain ⟨f,ok⟩ := good _ _ loc
  have same (q : Cell n) : Here (u ++ d :: s) q → Here (u ++ r :: s) q := by
    simp [here_iff]
  refine Colouring.complete j f (by simp) ?_
    (fun q t hq ht => ok.edge q t (same _ hq) (same _ ht))
    (fun q hq rim => ok.border q (same _ hq) (by simpa [Border] using rim))
  rintro ⟨t,k⟩ a ⟨row,data,mark⟩
  simp only at data mark
  by_cases pre : t < u.length
  · rw [List.getElem?_append_left pre] at data
    exact ok.pin _ a ⟨row,by simp only; rw [List.getElem?_append_left pre,data],mark⟩
      (by simp only [ne_eq,Prod.mk.injEq]; omega)
  have after : u.length ≤ t := by omega
  rw [List.getElem?_append_right after] at data
  by_cases mid : t = u.length
  · subst t
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at data
    subst row
    rw [rest] at mark
    split at mark
    · contradiction
    · rename_i ne
      exact ok.pin _ a ⟨r,by simp,mark⟩
        (by simp [ne])
  · rw [show t-u.length = (t-u.length-1)+1 by omega,List.getElem?_cons_succ] at data
    apply ok.pin _ a
    · exact ⟨row,by simp only; rw [List.getElem?_append_right after,
        show t-u.length = (t-u.length-1)+1 by omega,List.getElem?_cons_succ,data],mark⟩
    · simp [mid]

theorem minimal (palette : (rect n j).budget ((rect n j).seen w))
    (no : ¬ (rect n j).can w) (good : ∀ p k, Placed w p k → ∃ f, Good w p f) :
    (rect n j).minimal w := ⟨palette,no,fun _ h => one h good⟩

/-- Discard the centre line of a released board, restoring the colour
of the released pin. Outside that line its incident edges run only to
pins of different colours. -/
theorem restore (ok : Good w p g) (pin : Placed w p k)
    (rim : Border w p → k ≠ 1)
    (near : ∀ q, Here w q → Touch p q → ¬ Line c a b q →
      ∃ d, Placed w q d ∧ k ≠ d) :
    Outside w c a b (change g p k) := by
  have safe (q : Cell n) (hq : Here w q) (step : Touch p q)
      (miss : ¬ Line c a b q) : change g p k p ≠ change g p k q := by
    have ne := apart (flip step)
    obtain ⟨d,mark,diff⟩ := near q hq step miss
    rw [atPoint,keep _ _ ne,ok.pin q _ mark ne]
    exact diff
  constructor
  · intro q d mark
    by_cases eq : q = p
    · subst q
      rw [atPoint]
      exact Colouring.unique pin mark
    exact (keep _ _ eq).trans (ok.pin q d mark eq)
  · intro q hq side
    by_cases eq : q = p
    · subst q
      rw [atPoint]
      exact rim side
    rw [keep _ _ eq]
    exact ok.border q hq side
  · intro q r hq hr oq or' adj
    by_cases same : q = p
    · subst q
      exact safe r hr adj or'
    by_cases same' : r = p
    · subst r
      exact Ne.symm (safe q hq (flip adj) oq)
    rw [keep _ _ same,keep _ _ same']
    exact ok.edge _ _ hq hr adj

open ColourRun RowLedger

variable {T : List (Cell n)} {y m : Nat}

theorem clearBand (B : Band w T y m) (G : Group n) :
    Clear w G.c (y+1) (y+m-2) := by
  intro t lo hi
  have long := B.long
  have inside : ColourRun.Inner y m t := by unfold ColourRun.Inner; omega
  have ht := tree B G inside
  exact ⟨B.core.sub _ ht,(clean (B.run.2 t (by omega) (by omega)) G.c).1 ht⟩

/-- A horizontal letter in a clean row has no second tree neighbour.
If the entire neighbouring row is clean, there are no hidden free
cells there either. -/
theorem neighbours (B : Band w T y m) (G : Group n)
    (inside : ColourRun.Inner y m t) {i : Fin n}
    (pin : Marked w (t,i)) (adj : Touch (t,i) (t,G.c))
    (step : Touch (t,i) q) (other : q ≠ (t,G.c)) : Marked w q := by
  have lo := inside.1
  have hi := inside.2
  have near : y ≤ q.1 ∧ q.1 < y+m := by
    simp only [Touch,Forward] at step
    omega
  rcases insideRow B near.1 near.2 q.2 with mark | mem
  · exact mark
  have notTree : (t,i) ∉ T := fun h => (B.core.sub _ h).2 pin
  have one := (clean (B.run.2 t (by omega) (by omega)) i).2 notTree
  have nd : [q,(t,G.c)].Nodup := by simp [other]
  have two : 2 ≤ TreeCount.degree T (t,i) := by
    apply Degree.card_le nd
    intro r hr
    rcases List.mem_cons.mp hr with e | h
    · subst r
      exact List.mem_filter.mpr ⟨mem,(TreeCount.adjacent_iff _ _).mpr step⟩
    · rw [List.mem_singleton.mp h]
      exact List.mem_filter.mpr ⟨tree B G inside,(TreeCount.adjacent_iff _ _).mpr adj⟩
  omega

/-- Every centre path in an original clean band has a real exterior
colouring, obtained from a release of its first left letter. -/
theorem oldOutside (B : Band w T y m) (C : Colours w T) (G : Group n) :
    ∃ g, Outside w G.c (y+1) (y+m-2) g := by
  have long := B.long
  have inside : ColourRun.Inner y m (y+1) := by unfold ColourRun.Inner; omega
  have adj : Touch (y+1,G.l) (y+1,G.c) := .inl (.inr ⟨rfl,G.first⟩)
  have pin := (flanks B G (t := y+1) (by omega) (by omega)).1
  have loc := placed C pin
  obtain ⟨g,ok,_⟩ := changed B.minimal loc
  refine ⟨_,restore ok loc (C.proper.border _ (.inl pin)) ?_⟩
  intro q _ step miss
  have other : q ≠ (y+1,G.c) := by
    rintro rfl
    exact miss ⟨by simp,by simp only; omega,rfl⟩
  have mark := neighbours B G inside pin adj step other
  exact ⟨_,placed C mark,C.proper.edge _ _ (.inl pin) (.inl mark) step⟩

end Strip.BandRelease
