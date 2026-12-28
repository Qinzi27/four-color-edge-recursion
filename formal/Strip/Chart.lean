import Strip.Label

/-!
# Local colour rules on the actual two-budget board

The two pin colours are a and b. The two absent colours are the frame
and s. The label at x towards y is read in a witness with x omitted.
Only labels directed from a tree cell to an actual neighbour are used.
-/

namespace Strip.Chart

open Grid Prune Cells Cost Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {x y u v : Cell n} {c d : Fin 4}

structure Data (w : List (Pins n)) (T : List (Cell n)) where
  core : Critical w T
  a : Fin 4
  b : Fin 4
  s : Fin 4
  ab : a ≠ b
  af : a ≠ 1
  bf : b ≠ 1
  sf : s ≠ 1
  sa : s ≠ a
  sb : s ≠ b
  pins : ∀ q r, Placed w q r → r = a ∨ r = b
  L : Cell n → Cell n → Fin 4
  paint : ∀ p, p ∈ T → Paint w (T.erase p) (L p)
  rev : ∀ p q, p ∈ T → q ∈ T → Touch p q → L p q = L q p

theorem obtainData (h : (rect n 2).minimal w) (many : 2 < countWord w)
    (K : Critical w T) : Nonempty (Data w T) := by
  obtain ⟨a, b, ab, af, bf, pins⟩ := TwoPalette.reduce h many
  have spare : ∃ s : Fin 4, s ≠ 1 ∧ s ≠ a ∧ s ≠ b := by
    by_cases zero : (0 : Fin 4) ≠ a ∧ (0 : Fin 4) ≠ b
    · exact ⟨0, by decide, zero⟩
    by_cases second : (2 : Fin 4) ≠ a ∧ (2 : Fin 4) ≠ b
    · exact ⟨2, by decide, second⟩
    · exact ⟨3, by decide, by omega, by omega⟩
  obtain ⟨s, sf, sa, sb⟩ := spare
  obtain ⟨L, paint, rev, _⟩ := Label.labels K
  exact ⟨⟨K, a, b, s, ab, af, bf, sf, sa, sb, pins, L, paint, rev⟩⟩

variable (D : Data w T)

def Pal (c : Fin 4) : Prop := c = D.a ∨ c = D.b

theorem third (hc : Pal D c) (hd : Pal D d) (cd : c ≠ d)
    {e : Fin 4} (he : Pal D e) : e = c ∨ e = d := by
  unfold Pal at *
  omega

theorem notFrame (hc : Pal D c) : c ≠ 1 := by
  rcases hc with rfl | rfl
  · exact D.af
  · exact D.bf

include D in
theorem inner (hx : x ∈ T) (xy : Touch x y) (yh : Here w y) :
    Inside w (T.erase x) y := by
  apply (Core.other D.core hx _).mpr
  refine ⟨?_, Ne.symm (apart xy)⟩
  by_cases pin : Marked w y
  · exact Or.inl pin
  · exact Or.inr (Tight.closed D.core hx xy ⟨yh, pin⟩)

theorem unique (hx : x ∈ T) (xy : Touch x y) (xu : Touch x u)
    (yh : Here w y) (uh : Here w u) (eq : D.L x y = D.L x u) : y = u :=
  Tight.distinct D.core hx (D.paint _ hx) (inner D hx xy yh) (inner D hx xu uh) xy xu eq

theorem pinConflict (hx : x ∈ T) (xy : Touch x y) (hy : Here w y)
    (yu : Touch y u) (mark : Placed w u c) (away : x ≠ u) : D.L x y ≠ c := by
  intro eq
  rcases inner D hx xy hy with pin | mem
  · have ne := (D.paint _ hx).edge y u (.inl pin) (.inl ⟨c, mark⟩) yu
    exact ne (eq.trans ((D.paint _ hx).pin _ _ mark).symm)
  · have ty := List.mem_of_mem_erase mem
    apply away
    exact unique D ty (Core.flip xy) yu (D.core.sub _ hx).1 (here mark)
      (((D.rev _ _ hx ty xy).symm.trans eq).trans ((D.paint _ ty).pin _ _ mark).symm)

theorem square (K : Critical w T) (hx : x ∈ T) (hy : y ∈ T) (hu : u ∈ T)
    (hv : v ∈ T) (xy : Touch x y) (xu : Touch x u)
    (yv : Touch y v) (uv : Touch u v) (xv : x ≠ v) (yu : y ≠ u) : False := by
  obtain ⟨Q, start, _, closed, only⟩ := Branches.branch K hx hy xy
  have qv := closed y v start (((erase_info K.nd hx).2.2 v).mpr ⟨hv, Ne.symm xv⟩) yv
  have qu := closed v u qv (((erase_info K.nd hx).2.2 u).mpr
    ⟨hu, Ne.symm (apart xu)⟩) (Core.flip uv)
  exact yu (only u xu qu).symm

/-- Adjacent trees cannot see the same colour across a parallel pair
of edges. The four possibilities use a square, a pin conflict or both. -/
theorem parallel (hx : x ∈ T) (hy : y ∈ T) (xy : Touch x y)
    (xu : Touch x u) (yv : Touch y v) (uv : Touch u v)
    (uh : Here w u) (vh : Here w v) (xv : x ≠ v) (yu : y ≠ u) :
    D.L x u ≠ D.L y v := by
  intro eq
  rcases inner D hx xu uh with ⟨a, pin⟩ | tu
  · exact pinConflict D hy yv vh (Core.flip uv) pin yu
      (eq.symm.trans ((D.paint _ hx).pin _ _ pin))
  rcases inner D hy yv vh with ⟨a, pin⟩ | tv
  · exact pinConflict D hx xu uh uv pin xv (eq.trans ((D.paint _ hy).pin _ _ pin))
  exact square D.core hx hy (List.mem_of_mem_erase tu) (List.mem_of_mem_erase tv)
    xy xu yv uv xv yu

theorem forced (hx : x ∈ T) (xy : Touch x y) (yh : Here w y)
    (off : ¬ Pal D (D.L x y)) : y ∈ T := by
  rcases inner D hx xy yh with ⟨a, pin⟩ | ty
  · apply False.elim
    apply off
    rw [(D.paint _ hx).pin _ _ pin]
    exact D.pins _ _ pin
  · exact List.mem_of_mem_erase ty

theorem source (hx : x ∈ T) (hc : Pal D c) :
    ∃ y, Touch x y ∧ Here w y ∧ D.L x y = c := by
  rcases Core.covered D.core hx (D.paint _ hx) c with ⟨_, eq⟩ | ⟨q, adj, good, eq⟩
  · exact False.elim (notFrame D hc eq)
  refine ⟨q, adj, ?_, eq⟩
  rcases good with ⟨a, pin⟩ | mem
  · exact here pin
  · exact (D.core.sub _ (List.mem_of_mem_erase mem)).1

/-- At an interior tree, either of the two absent colours must occur
on a tree edge. Choose one avoiding a specified direction's label. -/
theorem spare (hx : x ∈ T) (side : ¬ Border w x) (avoid : Fin 4) :
    ∃ q, q ∈ T ∧ Touch x q ∧ ¬ Pal D (D.L x q) ∧ D.L x q ≠ avoid := by
  have choose : ∃ e : Fin 4, ¬ Pal D e ∧ e ≠ avoid := by
    by_cases eq : (1 : Fin 4) = avoid
    · exact ⟨D.s, fun h => h.elim D.sa D.sb, fun h => D.sf (h.trans eq.symm)⟩
    · exact ⟨1, fun h => h.elim (Ne.symm D.af) (Ne.symm D.bf), eq⟩
  obtain ⟨e, off, ne⟩ := choose
  obtain ⟨q, tq, adj, eq⟩ := Tight.missing D.core hx (D.paint _ hx) e
    (fun r pin => off (D.pins r e pin)) (fun h => False.elim (side h))
  exact ⟨q, tq, adj, eq.symm ▸ off, fun h => ne (eq.symm.trans h)⟩

end Strip.Chart
