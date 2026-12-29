import Strip.CapLock

/-!
# Changing the ordered palette of one half of a comb

The frame must stay fixed. Both directions act on every full colouring
and on the position of a single release. This allows a certified pair
of pieces to be used with either phase of any two-colour palette.
-/
namespace Strip.CapRows
open Grid

abbrev C := Fin 4
structure Change where
  f : C → C
  g : C → C
  fg : ∀ c, f (g c) = c
  gf : ∀ c, g (f c) = c
  frame : f 1 = 1

def Change.inv (p : Change) : Change := ⟨p.g,p.f,p.gf,p.fg,by simpa only [p.frame] using p.gf 1⟩

private def put (a b s i : C) : C :=
  if i=0 then a else if i=2 then b else if i=1 then 1 else s

private def get (a b i : C) : C :=
  if i=a then 0 else if i=b then 2 else if i=1 then 1 else 3

theorem change (a b : C) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b) :
    ∃ p : Change, p.f 0 = a ∧ p.f 2 = b := by
  have ok : ∀ x y : C, x ≠ 1 → y ≠ 1 → x ≠ y → ∃ s : C,
      (∀ i, put x y s (get x y i) = i) ∧
      (∀ i, get x y (put x y s i) = i) := by decide +kernel
  obtain ⟨s,l,r⟩ := ok a b af bf ab
  exact ⟨⟨put a b s,get a b,l,r,rfl⟩,rfl,rfl⟩

variable (p : Change) {u v : Word} {x y : Row} {a b : C}

def Change.row (r : Pins 18) : Pins 18 := fun i => (r i).map p.f
def Change.word (u : Word) : Word := u.map p.row

theorem Change.restore (u : Word) : p.inv.word (p.word u) = u := by
  have e (r : Pins 18) : p.inv.row (p.row r) = r := by
    funext i
    simp only [row,inv]
    cases r i <;> simp [p.gf]
  induction u with
  | nil => rfl
  | cons r w ih =>
    change p.inv.row (p.row r) :: p.inv.word (p.word w) = r :: w
    rw [e,ih]

theorem Change.count (u : Word) : countWord (p.word u) = countWord u := by
  have same (r : Pins 18) : pinCount (p.row r) = pinCount r := by
    simp [pinCount,row]
  simp [word,countWord,List.map_map,Function.comp_def,same]

private theorem inject (a b : C) (ne : a ≠ b) : p.f a ≠ p.f b := by
  intro e
  exact ne (by rw [←p.gf a,e,p.gf])

private theorem ends (h : M.ends u x) : M.ends (p.word u) (p.f ∘ x) := by
  obtain ⟨z,hz,run⟩ := h
  refine ⟨p.f ∘ z,fun i => by simp [hz i,p.frame],?_⟩
  clear hz
  induction u generalizing z with
  | nil =>
    change z = x at run
    subst z
    rfl
  | cons b w ih =>
    obtain ⟨r,⟨vert,horiz,side,pins⟩,tail⟩ := run
    refine ⟨p.f ∘ r,⟨fun i => inject p _ _ (vert i),fun i j h => inject p _ _ (horiz i j h),
      ?_,?_⟩,ih r tail⟩
    · intro i h
      exact (p.frame ▸ inject p _ _ (side i h))
    · intro i c mark
      change (b i).map p.f = some c at mark
      cases e : b i with
      | none => simp [e] at mark
      | some k => simpa [pins i k e] using Option.some.inj (by simpa [e] using mark :
          some (p.f k) = some c)

private theorem bridge (h : Bridge x y) : Bridge (p.f ∘ x) (p.f ∘ y) := by
  obtain ⟨z,⟨vert,horiz,side,_⟩,tail⟩ := h
  refine ⟨p.f ∘ z,⟨fun i => inject p _ _ (vert i),fun i j h => inject p _ _ (horiz i j h),
    ?_,fun _ _ bad => nomatch bad⟩,fun i => inject p _ _ (tail i)⟩
  intro i h
  exact p.frame ▸ inject p _ _ (side i h)

private theorem paint (h : M.can (join u v)) : M.can (join (p.word u) (p.word v)) := by
  obtain ⟨x,y,u,v,b⟩ := (connect _ _).mp h
  exact (connect _ _).mpr ⟨_,_,ends p u,ends p v,bridge p b⟩

private theorem one (h : M.one u v) : M.one (p.word u) (p.word v) := by
  obtain ⟨l,r,x,y,⟨i,c,h,e⟩,rfl,rfl⟩ := h
  refine ⟨p.word l,p.word r,p.row x,p.row y,⟨i,p.f c,by simp [Change.row,h],?_⟩,
    by simp [Change.word],by simp [Change.word]⟩
  intro k
  simp only [Change.row,e]
  split <;> rfl

theorem Pair.recolour (h : Pair u v) : Pair (p.word u) (p.word v) := by
  refine ⟨?_,?_,?_⟩
  · intro bad
    exact h.bad (by simpa only [Change.restore] using paint p.inv bad)
  · intro w rel
    have back := one p.inv rel
    rw [Change.restore] at back
    have e : p.word (p.inv.word w) = w := p.inv.restore w
    simpa only [e] using paint p (h.left _ back)
  · intro w rel
    have back := one p.inv rel
    rw [Change.restore] at back
    have e : p.word (p.inv.word w) = w := p.inv.restore w
    simpa only [e] using paint p (h.right _ back)

theorem Lock.recolour (l : Lock u a b) : Lock (p.word u) (p.f a) (p.f b) := by
  have altEq : p.f ∘ alt a b = alt (p.f a) (p.f b) := by
    funext i
    simp only [Function.comp_apply,alt]
    split <;> rfl
  refine ⟨?_,altEq ▸ ends p l.existsRow,?_⟩
  · rintro c ⟨r,h,i,e⟩
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
    change (q i).map p.f = some c at e
    cases eq : q i with
    | none => simp [eq] at e
    | some k =>
      have pVert : p.f k = c := by simpa [eq] using e
      rw [← pVert]
      exact (l.palette k ⟨q,mem,i,eq⟩).imp (congrArg p.f) (congrArg p.f)
  · intro r h
    have back := ends p.inv h
    rw [Change.restore] at back
    rw [←altEq,←l.only _ back]
    exact funext fun i => (p.fg (r i)).symm

end Strip.CapRows
