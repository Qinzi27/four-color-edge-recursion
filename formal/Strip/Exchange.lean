import Strip.Wide

/-!
# Exchanging suffixes at a pinned row

Use a pair of ordinary full-row languages, one in each direction. Only
rows satisfying the pins at the cut are kept. A release *in* the cut
row may violate those pins, so keep one shared complete row for each
such release as well. This construction uses no scan or pruning oracle.
-/
namespace Strip.Exchange

open Grid

variable {n j : Nat}
abbrev Word (n : Nat) := List (Pins n)
abbrev Key (n : Nat) := Pins n × (Fin n → Full n)
abbrev Sets (n : Nat) := (Full n → Prop) × (Full n → Prop)
abbrev Code (n : Nat) := Key n × Sets n

/-- A possible exit from the prefix can still reach the bottom frame. -/
def exits (j : Nat) (r : Word n) (z : Full n) : Prop :=
  ∃ y, (rect n j).walk z r y ∧ (rect n j).stop y

theorem join (j : Nat) (l r : Word n) :
    (rect n j).can (l ++ r) ↔ ∃ z, (rect n j).ends l z ∧ exits j r z := by
  constructor
  · rintro ⟨y,⟨x,start,path⟩,stop⟩
    obtain ⟨z,left,right⟩ := ((rect n j).walk_append l r x y).mp path
    exact ⟨z,⟨x,start,left⟩,y,right,stop⟩
  · rintro ⟨z,⟨x,start,left⟩,y,right,stop⟩
    exact ⟨y,⟨x,start,((rect n j).walk_append l r x y).mpr ⟨z,left,right⟩⟩,stop⟩

def fit (p : Pins n) (z : Full n) : Prop :=
  ((∀ i : Fin n, i.val = 0 → z i ≠ 1) ∧
    ∀ i k : Fin n, i.val + 1 = k.val → z i ≠ z k) ∧
    ∀ i c, p i = some c → z i = c

theorem fits {l : Word n} {p : Pins n} {z : Full n}
    (endAt : (rect n j).ends (l ++ [p]) z) : fit p z := by
  rw [Machine.ends_snoc] at endAt
  obtain ⟨x,_,_,h,b,g⟩ := endAt
  exact ⟨⟨fun i hi => b i (.inl hi),h⟩,g⟩

def clearAt (p : Pins n) (i : Fin n) : Pins n :=
  fun k => if k = i then none else p k

/-- The free choices at unpinned columns impose no condition. -/
structure Mark (j : Nat) (l r : Word n) (c : Code n) : Prop where
  real : (rect n j).minimal (l ++ r)
  front : c.2.1 = (rect n j).ends l
  back : c.2.2 = fun z => fit c.1.1 z ∧ exits j r z
  seam : ∃ u, l = u ++ [c.1.1] ∧ ∀ i, c.1.1 i ≠ none →
    (rect n j).ends (u ++ [clearAt c.1.1 i]) (c.1.2 i) ∧ exits j r (c.1.2 i)

theorem mark {u r : Word n} {p : Pins n}
    (h : (rect n j).minimal ((u ++ [p]) ++ r)) :
    ∃ c : Code n, c.1.1 = p ∧ Mark j (u ++ [p]) r c ∧
      ∀ i, c.1.1 i = none → c.1.2 i = fun _ => 0 := by
  have ex (i : Fin n) : ∃ z, p i ≠ none →
      (rect n j).ends (u ++ [clearAt p i]) z ∧ exits j r z := by
    cases hi : p i with
    | none => exact ⟨fun _ => 0,fun ne => False.elim (ne rfl)⟩
    | some a =>
      have can := h.2.2 ((u ++ [clearAt p i]) ++ r)
        ⟨u,r,p,clearAt p i,⟨i,a,hi,fun _ => rfl⟩,by simp,by simp⟩
      obtain ⟨z,res⟩ := (join _ _ _).mp can
      exact ⟨z,fun _ => res⟩
  let f := fun i => if p i = none then fun _ => (0 : Fin 4) else Classical.choose (ex i)
  have loc (i : Fin n) (ne : p i ≠ none) :
      (rect n j).ends (u ++ [clearAt p i]) (f i) ∧ exits j r (f i) := by
    unfold f
    rw [if_neg ne]
    exact Classical.choose_spec (ex i) ne
  exact ⟨((p,f),( (rect n j).ends (u ++ [p]),fun z => fit p z ∧ exits j r z)),
    rfl,⟨h,rfl,rfl,u,rfl,loc⟩,fun i hi => if_pos hi⟩

variable {l r s t : Word n} {c : Code n}

theorem disjoint (h : Mark j l r c) (z : Full n) (a : c.2.1 z) (b : c.2.2 z) : False := by
  rw [h.front] at a
  rw [h.back] at b
  exact h.real.2.1 ((join _ _ _).mpr ⟨z,a,b.2⟩)

/-- A hybrid uses the left prefix of one critical word and the right
suffix of another. The palette side condition is automatic when the
two cuts come from the very same word. -/
theorem hybrid (a : Mark j l r c) (b : Mark j s t c)
    (same : l ++ r = s ++ t) : (rect n j).minimal (l ++ t) := by
  obtain ⟨palette,small,used⟩ := a.real.1
  have front : (rect n j).ends s = (rect n j).ends l := b.front.symm.trans a.front
  refine ⟨⟨palette,small,?_⟩,?_,?_⟩
  · rintro k ⟨p,mem,hp⟩
    apply used
    refine ⟨p,?_,hp⟩
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_append.mpr (.inl left)
    · rw [same]
      exact List.mem_append.mpr (.inr right)
  · intro can
    obtain ⟨z,left,right⟩ := (join _ _ _).mp can
    exact b.real.2.1 ((join _ _ _).mpr ⟨z,front.symm ▸ left,right⟩)
  · intro v hv
    rcases Wide.release_append hv with ⟨w,rel,rfl⟩ | ⟨w,rel,rfl⟩
    · obtain ⟨u,eq,loc⟩ := a.seam
      subst l
      rcases ((rect n j).one_snoc u c.1.1 w).mp rel with
        ⟨d,early,rfl⟩ | ⟨p,last,rfl⟩
      · obtain ⟨x,y,p,q,hp,hu,hd⟩ := early
        have can := a.real.2.2 ((d ++ [c.1.1]) ++ r)
          ⟨x,y ++ [c.1.1] ++ r,p,q,hp,by simp [hu],by simp [hd]⟩
        obtain ⟨z,left,right⟩ := (join _ _ _).mp can
        have mem : c.2.2 z := by rw [a.back]; exact ⟨fits left,right⟩
        rw [b.back] at mem
        exact (join _ _ _).mpr ⟨z,left,mem.2⟩
      · obtain ⟨i,k,hi,hp⟩ := last
        have neq : c.1.1 i ≠ none := by rw [hi]; simp
        have samePin : p = clearAt c.1.1 i := funext hp
        rw [samePin]
        obtain ⟨_,_,other⟩ := b.seam
        exact (join _ _ _).mpr ⟨c.1.2 i,(loc i neq).1,(other i neq).2⟩
    · obtain ⟨x,y,p,q,hp,ht,hw⟩ := rel
      have can := b.real.2.2 (s ++ w) ⟨s ++ x,y,p,q,hp,by simp [ht],by simp [hw]⟩
      obtain ⟨z,left,right⟩ := (join _ _ _).mp can
      rw [front] at left
      exact (join _ _ _).mpr ⟨z,left,right⟩

end Strip.Exchange
