import Strip.CapRows

/-!
# The two interfaces of a blank comb row

All sixteen interior sites of each neighbouring row are pinned. If one
rim pair misses a palette colour, put that colour on the empty row at
that rim. Across the next sixteen sites alternate the spare colour and
the frame colour, ending with the frame colour. The last rim has only
three forbidden colours. This would extend the board. Consequently the
two interfaces are opposite alternating rows at every column.
-/

namespace Strip.CapRows
open Grid

def Inside (u : Word) : Prop :=
  ∃ t p, u = t ++ [p] ∧ ∀ i : Fin 18, 0 < i.val → i.val < 17 → p i ≠ none

def alt (a b : Fin 4) : Row := fun i => if i.val%2 = 0 then a else b

structure Lock (u : Word) (a b : Fin 4) : Prop where
  palette : Uses u a b
  existsRow : M.ends u (alt a b)
  only : ∀ x, M.ends u x → x = alt a b

variable {u v w : Word} {a b : Fin 4} {x y : Row}

theorem Uses.flip (h : Uses u a b) : Uses u b a := fun c k => (h c k).symm

theorem Inside.release (h : Inside u) : ∃ v, M.one u v := by
  obtain ⟨t,p,rfl,h⟩ := h
  cases e : p 1 with
  | none => exact False.elim (h 1 (by decide) (by decide) e)
  | some c => exact ⟨t ++ [Exchange.clearAt p 1],t,[],p,_,⟨1,c,e,fun _ => rfl⟩,rfl,rfl⟩

private theorem endpoint (h : Pair u v) (r : Inside v) : ∃ x, M.ends u x := by
  obtain ⟨d,p⟩ := r.release
  obtain ⟨x,_,hx,_⟩ := (connect _ _).mp (h.right d p)
  exact ⟨x,hx⟩

def Middle (a b : Fin 4) (x : Row) : Prop :=
  ∀ i, 0 < i.val → i.val < 17 → x i = a ∨ x i = b

private theorem facts (p : Uses u a b) (l : Inside u) (e : M.ends u x) :
    Middle a b x ∧ ∀ i j : Fin 18, i.val+1=j.val → x i ≠ x j := by
  obtain ⟨t,q,rfl,h⟩ := l
  rw [Machine.ends_snoc] at e
  obtain ⟨_,_,_,adj,_,pin⟩ := e
  refine ⟨?_,adj⟩
  intro i lo hi
  cases eq : q i with
  | none => exact False.elim (h i lo hi eq)
  | some c =>
    rw [pin i c eq]
    exact p c ⟨q,by simp,i,eq⟩

private theorem spare (a b : Fin 4) : ∃ s : Fin 4, s ≠ 1 ∧ s ≠ a ∧ s ≠ b := by
  revert a b
  decide +kernel

set_option maxHeartbeats 1000000

private theorem legal {k l : Fin 18} (ends : (k=0 ∧ l=17) ∨ (k=17 ∧ l=0))
    {c d s : Fin 4} (cs : c ≠ s) (cf : c ≠ 1) (df : d ≠ 1) (sf : s ≠ 1) :
    let z : Row := fun i =>
      if i = k then c else if i = l then d else if i.val%2 = k.val%2 then 1 else s
    (∀ i j : Fin 18, i.val+1=j.val → z i ≠ z j) ∧
      (∀ i : Fin 18, (i.val=0 ∨ i.val+1=18) → z i ≠ 1) := by
  intro z
  constructor
  · intro i j step
    unfold z
    repeat' first | omega | split
  · intro i side
    unfold z
    repeat' first | omega | split

private theorem openEnd (x y : Row) (af : a ≠ 1) (bf : b ≠ 1) (mx : Middle a b x) (my : Middle a b y)
    (c : Fin 4) (nc : c ≠ 1) (pc : c = a ∨ c = b) (k : Fin 18)
    (rim : k = 0 ∨ k = 17) (hx : x k ≠ c) (hy : y k ≠ c) : Bridge x y := by
  obtain ⟨s,sf,sa,sb⟩ := spare a b
  let l : Fin 18 := if k = 0 then 17 else 0
  have ends : (k=0 ∧ l=17) ∨ (k=17 ∧ l=0) := by
    rcases rim with rfl|rfl <;> simp [l]
  obtain ⟨d,df,dx,dy⟩ := spare (x l) (y l)
  have cs : c ≠ s := by omega
  let z : Row := fun i =>
    if i = k then c else if i = l then d else if i.val%2 = k.val%2 then 1 else s
  have above (r : Row) (m : Middle a b r) (rk : r k ≠ c) (rl : d ≠ r l) (i : Fin 18) :
      r i ≠ z i := by
    unfold z
    split
    · subst i; exact rk
    split
    · subst i; exact rl.symm
    have := m i (by omega) (by omega)
    split
    · exact this.elim (fun e => e.symm ▸ af) (fun e => e.symm ▸ bf)
    · exact this.elim (fun e => e.symm ▸ sa.symm) (fun e => e.symm ▸ sb.symm)
  obtain ⟨adj,rim⟩ := legal ends cs nc df sf
  exact ⟨z,⟨above x mx hx dx,adj,rim,fun _ _ bad => nomatch bad⟩,
    fun i => (above y my hy dy i).symm⟩

private theorem same (xx : Middle a b x) (yy : Middle a b y)
    (e : ¬ Bridge x y) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b)
    (k : Fin 18) (rim : k = 0 ∨ k = 17) :
    (x k = a ∧ y k = b) ∨ (x k = b ∧ y k = a) := by
  have ha := openEnd x y af bf xx yy a af (.inl rfl) k rim
  have hb := openEnd x y af bf xx yy b bf (.inr rfl) k rim
  have ka : x k = a ∨ y k = a := by
    by_cases h : x k = a
    · exact .inl h
    · exact .inr (Classical.byContradiction fun h' => e (ha h h'))
  have kb : x k = b ∨ y k = b := by
    by_cases h : x k = b
    · exact .inl h
    · exact .inr (Classical.byContradiction fun h' => e (hb h h'))
  omega

private theorem alternate (mid : Middle a b x)
    (adj : ∀ i j : Fin 18, i.val+1=j.val → x i ≠ x j)
    (start : x 0 = a) (last : x 17 = a ∨ x 17 = b) : x = alt a b := by
  funext k
  obtain ⟨i,hi⟩ := k
  induction i with
  | zero => exact start
  | succ i ih =>
    have old := ih (by omega)
    have ne := adj ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl
    have next : x ⟨i+1,hi⟩ = a ∨ x ⟨i+1,hi⟩ = b := by
      by_cases lt : i+1 < 17
      · exact mid _ (by simp) lt
      · rwa [show (⟨i+1,hi⟩ : Fin 18) = 17 by apply Fin.ext; change i+1=17; omega]
    simp only [alt] at old ⊢
    split at old <;> split <;> omega

private theorem polar (h : Pair u v) (p : Uses u a b) (q : Uses v a b)
    (l : Inside u) (r : Inside v) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b)
    (ex : M.ends u x) (ey : M.ends v y) :
    (x = alt a b ∧ y = alt b a) ∨ (x = alt b a ∧ y = alt a b) := by
  obtain ⟨mx,ax⟩ := facts p l ex
  obtain ⟨my,ay⟩ := facts q r ey
  have deny : ¬ Bridge x y := fun t => h.bad ((connect _ _).mpr ⟨x,y,ex,ey,t⟩)
  have endp := same mx my deny af bf ab 17 (.inr rfl)
  have lx : x 17 = a ∨ x 17 = b := by omega
  have ly : y 17 = a ∨ y 17 = b := by omega
  rcases same mx my deny af bf ab 0 (.inl rfl) with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨alternate mx ax u lx,alternate (fun i h k => (my i h k).symm) ay v ly.symm⟩
  · exact .inr ⟨alternate (fun i h k => (mx i h k).symm) ax u lx.symm,alternate my ay v ly⟩

theorem lock (h : Pair u v) (p : Uses u a b) (q : Uses v a b)
    (l : Inside u) (r : Inside v) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b) :
    (Lock u a b ∧ Lock v b a) ∨ (Lock u b a ∧ Lock v a b) := by
  obtain ⟨x,hx⟩ := endpoint h r
  obtain ⟨y,hy⟩ := endpoint h.flip l
  have ne : alt a b ≠ alt b a := fun e => ab (congrFun e 0)
  have rel (x y) := @polar u v a b x y h p q l r af bf ab
  rcases rel x y hx hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine .inl ⟨⟨p,hx,?_⟩,⟨q.flip,hy,?_⟩⟩
    · intro z hz; exact ((rel _ _ hz hy).resolve_right (fun e => ne e.2.symm)).1
    · intro z hz; exact ((rel _ _ hx hz).resolve_right (fun e => ne e.1)).2
  · refine .inr ⟨⟨p.flip,hx,?_⟩,⟨q,hy,?_⟩⟩
    · intro z hz; exact ((rel _ _ hz hy).resolve_left (fun e => ne e.2)).1
    · intro z hz; exact ((rel _ _ hx hz).resolve_left (fun e => ne e.1.symm)).2

theorem exchange {s t : Word} (h : Pair u v) (g : Pair s t)
    (l : Lock u a b) (r : Lock v b a) (i : Lock s a b) (j : Lock t b a) :
    M.minimal (join u t) := by
  apply Pair.minimal _ l.palette j.palette.flip
  refine ⟨?_,?_,?_⟩
  · intro fail
    obtain ⟨x,y,hx,hy,br⟩ := (connect _ _).mp fail
    rw [j.only y hy] at br
    exact h.bad ((connect _ _).mpr ⟨x,_,hx,r.existsRow,br⟩)
  · intro w rel
    obtain ⟨x,y,hx,hy,br⟩ := (connect _ _).mp (h.left w rel)
    rw [r.only y hy] at br
    exact (connect _ _).mpr ⟨x,_,hx,j.existsRow,br⟩
  · intro w rel
    obtain ⟨x,y,hx,hy,br⟩ := (connect _ _).mp (g.right w rel)
    rw [i.only x hx] at br
    exact (connect _ _).mpr ⟨_,y,l.existsRow,hy,br⟩

end Strip.CapRows
