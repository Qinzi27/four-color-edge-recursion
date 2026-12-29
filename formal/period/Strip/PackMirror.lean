import Strip.PackFinite

/-!
# Reflecting the local contradiction

The two sides have different fee bounds. Reversing the order of the rows
also reverses all vertical labels, including the outside buffer faces.
This lets us reuse the same propositional proof for the opposite order.
-/

namespace Strip.PackWindow
open PackTile PackLowCost

set_option maxHeartbeats 2000000

private theorem each {p q : Fin 18 → Prop}
    (h : allC p) (f : ∀ i, p i → q i) : allC q :=
  ⟨f _ h.1,
    f _ h.2.1,
    f _ h.2.2.1,
    f _ h.2.2.2.1,
    f _ h.2.2.2.2.1,
    f _ h.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem adjacent {p q : Fin 18 → Fin 18 → Prop}
    (h : pairs p) (f : ∀ i j, p i j → q i j) : pairs q :=
  ⟨f _ _ h.1,
    f _ _ h.2.1,
    f _ _ h.2.2.1,
    f _ _ h.2.2.2.1,
    f _ _ h.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    f _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem reflectLine (a : Row) (h : line a) : line (mirror a) := by
  refine ⟨each h.1 ?_,h.2⟩
  intro i g
  constructor
  · intro hx
    obtain ⟨hu,nw,ns,ne,ws,we,se⟩ := g.1 hx
    exact ⟨hu,Ne.symm ws,Ne.symm ns,se,Ne.symm nw,we,ne⟩
  · intro hx
    rcases g.2 hx with hu | ⟨p,nw,ns,ne⟩
    · exact .inl hu
    · exact .inr ⟨(congrArg Pin ns).mp p,ns.symm.trans nw,ns.symm,ns.symm.trans ne⟩

private theorem reflectStack (a b : Row) (h : stack a b) : stack (mirror b) (mirror a) := by
  refine ⟨each h.1 ?_,adjacent h.2 (fun _ _ f x y z t => f z t x y)⟩
  intro i g
  constructor
  · intro hx
    obtain ⟨u,v,e⟩ := g.1 hx.symm
    exact ⟨v,u,e.symm⟩
  · intro x y
    rcases g.2 y x with u | v | ne
    · exact .inr (.inl u)
    · exact .inl v
    · exact .inr (.inr (Ne.symm ne))

private theorem reflectLocal (a b c : Row) (h : localRow a b c) :
    localRow (mirror c) (mirror b) (mirror a) := by
  refine ⟨?_,h.2.1,?_⟩
  · simpa only [backed,P,X,U,mirror,or_left_comm] using h.1
  · simpa only [notFull,X,mirror,and_comm] using h.2.2

private theorem reflectTest (a b y w z : Row) (h : admissible a b y w z) :
    admissible (mirror z) (mirror w) (mirror y) (mirror b) (mirror a) := by
  obtain ⟨ha,hb,hy,hw,hz,ab,by',yw,wz,ta,bz,b,c,d,hit⟩ := h
  exact ⟨reflectLine z hz,reflectLine w hw,reflectLine y hy,reflectLine _ hb,
    reflectLine a ha,reflectStack w z wz,reflectStack y w yw,reflectStack _ y by',
    reflectStack _ _ ab,bz,ta,reflectLocal _ _ _ d,reflectLocal _ _ _ c,
    reflectLocal _ _ _ b,hit⟩

theorem reflect (f : ∀ a b y w z, admissible a b y w z →
    cheap b y w → small a b y → mild y w z → False) (a b y w z : Row)
    (h : admissible a b y w z) (cost : cheap b y w) (up : mild a b y) (down : small y w z) :
    False :=
  f _ _ _ _ _ (reflectTest _ _ _ _ _ h) (mirrorCheap _ _ _ cost)
    (mirrorSmall _ _ _ down) (mirrorMild _ _ _ up)

end Strip.PackWindow
