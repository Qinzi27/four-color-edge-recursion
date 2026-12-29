import Strip.Exchange

/-!
# Joining two pieces of an obstruction at an empty row

Read each piece inwards from its own frame. Extension becomes a symmetric
condition on two reachable rows. A single release occurs on exactly one of
the pieces, since the separating row has no pins.
-/

namespace Strip.CapRows
open Grid

abbrev Word := List (Pins 18)
abbrev Row := Full 18
abbrev M := rect 18 2
def space : Pins 18 := fun _ => none
def join (u v : Word) := u ++ space :: v.reverse

def Bridge (x y : Row) : Prop :=
  ∃ z : Row, M.edge x space z ∧ ∀ i, z i ≠ y i

theorem Bridge.flip {x y : Row} (h : Bridge x y) : Bridge y x := by
  obtain ⟨z,hex,hey⟩ := h
  exact ⟨z,⟨fun i => (hey i).symm,hex.2⟩,fun i => (hex.1 i).symm⟩

private theorem backwards (v : Word) (z : Row) :
    Exchange.exits 2 v z ↔ ∃ y, M.ends v.reverse y ∧ ∀ i, z i ≠ y i := by
  induction v generalizing z with
  | nil =>
    constructor
    · rintro ⟨y,eq,last⟩
      change z = y at eq
      subst y
      exact ⟨fun _ => 1,⟨fun _ => 1,fun _ => rfl,rfl⟩,last⟩
    · rintro ⟨y,⟨x,start,eq⟩,ne⟩
      change x = y at eq
      subst y
      exact ⟨z,rfl,fun i => fun e => ne i (e.trans (start i).symm)⟩
  | cons b v ih =>
    rw [List.reverse_cons, Machine.ends_snoc]
    constructor
    · rintro ⟨t,⟨y,edge,h⟩,last⟩
      obtain ⟨x,hx,ne⟩ := (ih y).mp ⟨t,h,last⟩
      exact ⟨y,⟨x,hx,fun i => (ne i).symm,edge.2⟩,edge.1⟩
    · rintro ⟨y,⟨x,hx,ne,ok⟩,hz⟩
      obtain ⟨t,h,last⟩ := (ih y).mpr ⟨x,hx,fun i => (ne i).symm⟩
      exact ⟨t,⟨y,⟨hz,ok⟩,h⟩,last⟩

theorem connect (u v : Word) :
    M.can (join u v) ↔ ∃ x y, M.ends u x ∧ M.ends v y ∧ Bridge x y := by
  rw [join, Exchange.join]
  constructor
  · rintro ⟨x,hx,t,⟨z,e,h⟩,last⟩
    obtain ⟨y,hy,ne⟩ := (backwards v.reverse z).mp ⟨t,h,last⟩
    rw [List.reverse_reverse] at hy
    exact ⟨x,y,hx,hy,z,e,ne⟩
  · rintro ⟨x,y,hx,hy,z,e,ne⟩
    obtain ⟨t,h,last⟩ := (backwards v.reverse z).mpr
      ⟨y,by rw [List.reverse_reverse]; exact hy,ne⟩
    exact ⟨x,hx,t,⟨z,e,h⟩,last⟩

theorem oneReverse {u v : Word} (h : M.one u v) : M.one u.reverse v.reverse := by
  obtain ⟨p,s,x,y,rel,rfl,rfl⟩ := h
  exact ⟨s.reverse,p.reverse,x,y,rel,by simp,by simp⟩

theorem countReverse (u : Word) : countWord u.reverse = countWord u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.reverse_cons,Wide.count_append,ih]
    simp [countWord,Nat.add_comm]

def Uses (u : Word) (a b : Fin 4) : Prop := ∀ c, M.seen u c → c = a ∨ c = b

/-- The argument needs no description of a changed boundary row. It retains
a bridge to the actual unchanged piece for every possible released word. -/
structure Pair (u v : Word) : Prop where
  bad : ¬ M.can (join u v)
  left : ∀ w, M.one u w → M.can (join w v)
  right : ∀ w, M.one v w → M.can (join u w)

variable {u v : Word} {a b : Fin 4}

theorem pair (h : M.minimal (join u v)) : Pair u v := by
  refine ⟨h.2.1,?_,?_⟩
  · rintro w ⟨p,s,x,y,rel,hu,hw⟩
    exact h.2.2 _ ⟨p,s ++ space :: v.reverse,x,y,rel,by simp [join,hu],by simp [join,hw]⟩
  · intro w step
    obtain ⟨p,s,x,y,rel,hv,hw⟩ := oneReverse step
    exact h.2.2 _ ⟨u ++ space :: p,s,x,y,rel,by simp [join,hv],by simp [join,hw]⟩

private theorem turn {u v : Word} (h : M.can (join u v)) : M.can (join v u) := by
  obtain ⟨x,y,hx,hy,e⟩ := (connect u v).mp h
  exact (connect v u).mpr ⟨y,x,hy,hx,e.flip⟩

theorem Pair.flip (h : Pair u v) : Pair v u :=
  ⟨fun c => h.bad (turn c),fun w r => turn (h.right w r),fun w r => turn (h.left w r)⟩

theorem Pair.minimal (h : Pair u v) (p : Uses u a b) (q : Uses v a b) :
    M.minimal (join u v) := by
  refine ⟨⟨[a,b],by simp,?_⟩,h.bad,?_⟩
  · rintro c ⟨x,mem,i,pin⟩
    simp only [join,List.mem_append,List.mem_cons,List.mem_reverse] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases mem with l | rfl | r
    · exact p c ⟨x,l,i,pin⟩
    · cases pin
    · exact q c ⟨x,r,i,pin⟩
  · intro d rel
    unfold join at rel
    rcases Wide.release_append rel with ⟨w,r,rfl⟩ | ⟨w,r,rfl⟩
    · exact h.left w r
    · change M.one ([space] ++ v.reverse) w at r
      rcases Wide.release_append r with ⟨w',r',rfl⟩ | ⟨w',r',rfl⟩
      · obtain ⟨p,s,x,y,⟨i,c,bad,_⟩,eq,_⟩ := r'
        have hx : x ∈ [space] := by rw [eq]; simp
        rw [List.mem_singleton.mp hx] at bad
        cases bad
      · have step := oneReverse r'
        rw [List.reverse_reverse] at step
        simpa [join] using h.right _ step

end Strip.CapRows
