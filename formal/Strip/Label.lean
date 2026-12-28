import Strip.TwoPalette
import Strip.Branches

/-!
# Canonical colours on critical edges

Different single-hole colourings agree at each neighbour of the hole:
otherwise replacing just one branch would free a colour at the hole.
A single slide now proves agreement between the two ends of an edge.
-/

namespace Strip.Label

open Grid Prune Cells Cost Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {x y : Cell n} {g h : Cell n → Fin 4}

/-- The branch containing y attaches to the missing cell x only at y. -/
theorem forced (K : Critical w T) (hx : x ∈ T) (hy : y ∈ T)
    (xy : Touch x y) (hg : Paint w (T.erase x) g) (hh : Paint w (T.erase x) h) :
    g y = h y := by
  classical
  obtain ⟨Q, root, sub, closed, only⟩ := Branches.branch K hx hy xy
  let u : Cell n → Fin 4 := fun p => if Q p then h p else g p
  have pinned (p : Cell n) (a : Fin 4) (loc : Placed w p a) : u p = a := by
    by_cases side : Q p
    · exact (show u p = h p from if_pos side).trans (hh.pin p a loc)
    · exact (show u p = g p from if_neg side).trans (hg.pin p a loc)
  have edge (p q : Cell n) (sp : Q p) (iq : Inside w (T.erase x) q)
      (adj : Touch p q) : u p ≠ u q := by
    have eq : u q = h q := by
      rcases iq with ⟨a, loc⟩ | mem
      · exact (pinned q a loc).trans (hh.pin q a loc).symm
      · exact if_pos (closed p q sp mem adj)
    rw [show u p = h p from if_pos sp, eq]
    exact hh.edge p q (Or.inr (sub p sp)) iq adj
  have paint : Paint w (T.erase x) u := by
    refine ⟨pinned, ?_, ?_⟩
    · intro p q ip iq adj
      by_cases sp : Q p
      · exact edge p q sp iq adj
      by_cases sq : Q q
      · exact Ne.symm (edge q p sq ip (Core.flip adj))
      rw [show u p = g p from if_neg sp, show u q = g q from if_neg sq]
      exact hg.edge p q ip iq adj
    · intro p ip side
      by_cases sp : Q p
      · rw [show u p = h p from if_pos sp]
        exact hh.border p ip side
      · rw [show u p = g p from if_neg sp]
        exact hg.border p ip side
  have iy := (other K hx y).mpr ⟨Or.inr hy, Ne.symm (apart xy)⟩
  rcases Core.covered K hx paint (g y) with ⟨side, eq⟩ | ⟨p, adj, ip, eq⟩
  · exact False.elim (Tight.avoidsFrame K hx hg side xy iy eq)
  · by_cases sp : Q p
    · have e := only p adj sp
      subst p
      exact eq.symm.trans (if_pos root)
    · rw [show u p = g p from if_neg sp] at eq
      have e := Tight.distinct K hx hg ip iy adj xy eq
      exact False.elim (sp (e.symm ▸ root))

theorem reverse (K : Critical w T) (hx : x ∈ T) (hy : y ∈ T) (xy : Touch x y)
    (hg : Paint w (T.erase x) g) (hh : Paint w (T.erase y) h) :
    g y = h x := by
  obtain ⟨u, ok, step, _⟩ := Slide.move K hx hy xy hg
  exact step.symm.trans (forced K hy hx (Core.flip xy) ok hh)

/-- At a critical vertex x, read the value of each neighbour after
deleting x. The restriction to edges of T is symmetric. -/
theorem labels (K : Critical w T) :
    ∃ L : Cell n → Cell n → Fin 4,
      (∀ p, p ∈ T → Paint w (T.erase p) (L p)) ∧
      (∀ p q, p ∈ T → q ∈ T → Touch p q → L p q = L q p) ∧
      (∀ p, p ∈ T → ∀ c : Fin 4, (Border w p ∧ c = 1) ∨
        ∃ q, Touch p q ∧ Inside w (T.erase p) q ∧ L p q = c) := by
  classical
  let L : Cell n → Cell n → Fin 4 := fun p =>
    if hp : p ∈ T then Classical.choose (K.drop p hp) else fun _ => 0
  have ok (p : Cell n) (hp : p ∈ T) : Paint w (T.erase p) (L p) := by
    unfold L
    rw [dif_pos hp]
    exact Classical.choose_spec (K.drop p hp)
  exact ⟨L, ok, fun p q hp hq adj => reverse K hp hq adj (ok p hp) (ok q hq),
    fun p hp => Core.covered K hp (ok p hp)⟩

/-- A colour missing from the pins induces an involution: for the
frame colour its domain excludes the boundary, otherwise it is all T. -/
theorem partners (K : Critical w T) (c : Fin 4) (unused : ∀ q, ¬ Placed w q c) :
    ∃ f : Cell n → Cell n, ∀ x, x ∈ T → (Border w x → c ≠ 1) →
      f x ∈ T ∧ Touch x (f x) ∧ (Border w (f x) → c ≠ 1) ∧ f (f x) = x := by
  classical
  obtain ⟨L, ok, symm, _⟩ := labels K
  let valid : Cell n → Prop := fun p => p ∈ T ∧ (Border w p → c ≠ 1)
  have mate (p : Cell n) (vp : valid p) :
      ∃ q, q ∈ T ∧ Touch p q ∧ L p q = c :=
    Tight.missing K vp.1 (ok p vp.1) c unused vp.2
  let f : Cell n → Cell n := fun p =>
    if vp : valid p then Classical.choose (mate p vp) else p
  have spec (p : Cell n) (vp : valid p) :
      f p ∈ T ∧ Touch p (f p) ∧ L p (f p) = c := by
    unfold f
    rw [dif_pos vp]
    exact Classical.choose_spec (mate p vp)
  refine ⟨f, ?_⟩
  intro p hp off
  obtain ⟨hq, adj, col⟩ := spec p ⟨hp, off⟩
  have seen := (other K hq p).mpr ⟨Or.inr hp, apart adj⟩
  have back := (symm p (f p) hp hq adj).symm.trans col
  have good : Border w (f p) → c ≠ 1 := by
    intro side eq
    exact Tight.avoidsFrame K hq (ok _ hq) side (Core.flip adj) seen (back.trans eq)
  obtain ⟨hr, step, colour⟩ := spec (f p) ⟨hq, good⟩
  have inside := (other K hq _).mpr ⟨Or.inr hr, Ne.symm (apart step)⟩
  exact ⟨hq, adj, good, Tight.distinct K hq (ok _ hq) inside seen step (Core.flip adj)
    (colour.trans back.symm)⟩

end Strip.Label
