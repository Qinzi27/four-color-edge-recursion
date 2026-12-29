import Strip.LocalNine

/-!
# Two colour readings after one release

Fix the palette before choosing a completion for each contact pin.
In the experiment we inspect both the released site and a neighbouring
site in that completion. The neighbour may itself be a tree site, a
pin or an unsupported cell. Choosing a new completion for the second
reading would lose the edge constraint between the two readings.

The construction starts from the same board colours as
`LocalNine.palette`. We keep the witnesses from `Prune.changed` until
all sites have been read. The original palette statement alone does
not expose that information.
-/
namespace Strip.ReleasePair

open Grid Prune Cells Cost Strip.Core CornerGrid ColourRun Incidence LocalNine

abbrev Sheet := Cell 18 → Fin 4

/-- The first argument of `g` selects a release, its second a site in
the corresponding colouring. When the first site is not a contact the
only condition is the frame constraint. -/
structure Reads (w : Board) (T : Sites) (pin : Sheet) (g : Cell 18 → Sheet) : Prop where
  changed : ∀ p, contact w T p → g p p ≠ pin p
  border : ∀ p q, Here w q → Border w q → g p q ≠ 0
  edge : ∀ p, contact w T p → ∀ x y, Here w x → Here w y → Touch x y → g p x ≠ g p y
  fixed : ∀ p, contact w T p → ∀ q, contact w T q → q ≠ p → g p q = pin q

variable {w : Board} {T P F : Sites} {pin : Sheet} {g : Cell 18 → Sheet}

/-- The replacement colour for the ordinary palette can be read on the
diagonal of the same table used for all the pair tests. -/
theorem Reads.release (R : Reads w T pin g) (p : Cell 18) (hp : contact w T p) :
    g p p ≠ pin p ∧ (Border w p → g p p ≠ 0) ∧
    ∀ q, contact w T q → Touch p q → g p p ≠ pin q := by
  refine ⟨R.changed p hp,R.border p p hp.1,?_⟩
  intro q hq adj
  rw [← R.fixed p hp q hq (Ne.symm (apart adj))]
  exact R.edge p hp p q hp.1 hq.1 adj

/-- Precisely the extra conditions on the colour at the neighbour.
The frame condition has no guard on the release. -/
structure Test (w : Board) (T : Sites) (pin : Sheet) (g : Cell 18 → Sheet)
    (p q : Cell 18) : Prop where
  frame : Border w q → g p q ≠ 0
  different : contact w T p → g p q ≠ g p p
  retained : contact w T p → ∀ r, contact w T r → r ≠ p → Touch q r → g p q ≠ pin r

theorem Reads.test (R : Reads w T pin g) {p q : Cell 18} (hq : Here w q)
    (adj : Touch q p) : Test w T pin g p q := by
  refine ⟨R.border p q hq,fun hp => R.edge p hp q p hq hp.1 adj,?_⟩
  intro hp r hr ne step
  rw [← R.fixed p hp r hr ne]
  exact R.edge p hp q r hq hr.1 step

/-- The two probes and all their reflected images in one-based coordinates. -/
theorem Reads.samples (R : Reads w T pin g) (long : 8 ≤ w.length) (v u : Bool) :
    let atSite := cell w.length v u
    Test w T pin g (atSite 8 1) (atSite 7 1) ∧
    Test w T pin g (atSite 7 16) (atSite 7 15) := by
  have inside (j : Nat) : Here w (cell w.length v u 7 j) := by
    have h : (cell w.length v u 7 j).1 < w.length := by
      cases v <;> simp [cell,yAt] <;> omega
    exact ⟨_,List.getElem?_eq_getElem h⟩
  refine ⟨R.test (inside 1) ?_,R.test (inside 15) ?_⟩
  all_goals
    cases v <;> cases u <;> simp [Touch,Forward,cell,yAt,xAt,Fin.ext_iff] <;> omega

/-- Rotate the frame colour 1 to 0. If the rotated missing colour
is nonzero, exchange it with 3. -/
private def code (a i : Fin 4) : Fin 4 :=
  if a = 1 then i - 1
  else if i = a then 3
  else if i = 0 then a - 1
  else i - 1

private theorem codes : ∀ a : Fin 4, (∀ i j, code a i = code a j → i = j) ∧
    code a 1 = 0 ∧ (code a a = 0 ∨ code a a = 3) := by decide

/-- A shared normalized palette and a family of full colourings after
individual releases on the given board. No hypothesis on the heights
or on which neighbours will be inspected is needed. -/
theorem project (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (many : 2 < countWord w) :
    ∃ C : Palette w T, ∃ g, Reads w T C.pin g := by
  classical
  obtain ⟨B⟩ := obtainColours h L many
  let f := code B.alpha
  obtain ⟨inj,frame,allowed⟩ := codes B.alpha
  have nz {i} (hi : i ≠ 1) : f i ≠ 0 := fun e => hi (inj _ _ (e.trans frame.symm))
  have marked {p} (hp : contact w T p) : Marked w p := by
    obtain ⟨here,off,x,tx,adj⟩ := hp
    exact Classical.byContradiction fun no => off (Tight.closed L.core tx adj ⟨here,no⟩)
  have completion (p) (hp : contact w T p) :=
    Prune.changed h (placed B (marked hp))
  let raw : Cell 18 → Sheet := fun p =>
    if hp : contact w T p then Classical.choose (completion p hp) else fun _ => 0
  have valid (p) (hp : contact w T p) : Good w p (raw p) ∧ raw p p ≠ B.letter p := by
    dsimp only [raw]
    rw [dif_pos hp]
    exact Classical.choose_spec (completion p hp)
  let paint : Sheet := fun p => f (B.letter p)
  let read : Cell 18 → Sheet := fun p q => f (raw p q)
  have R : Reads w T paint read := by
    constructor
    · exact fun p hp e => (valid p hp).2 (inj _ _ e)
    · intro p q hq side
      apply nz
      by_cases hp : contact w T p
      · exact (valid p hp).1.border q hq side
      · simp [raw,hp]
    · exact fun p hp x y hx hy adj e => (valid p hp).1.edge x y hx hy adj (inj _ _ e)
    · exact fun p hp q hq ne => congrArg f
        ((valid p hp).1.pin q _ (placed B (marked hq)) ne)
  have kept {x q} (tx : x ∈ T) (hq : Here w q) (adj : Touch x q) :
      Inside w (T.erase x) q := by
    apply (other L.core tx q).mpr
    refine ⟨?_,Ne.symm (apart adj)⟩
    by_cases tq : q ∈ T
    · exact .inr tq
    · exact .inl (marked ⟨hq,tq,x,tx,adj⟩)
  refine ⟨{
    missing := f B.alpha
    allowed := allowed
    pin := paint
    label := fun x q => f (B.edge x q)
    excluded := fun _ hp e => avoid B (marked hp) (inj _ _ e)
    rimPin := fun p hp b => nz (B.proper.border p (.inl (marked hp)) b)
    proper := fun p q hp hq a e =>
      B.proper.edge p q (.inl (marked hp)) (.inl (marked hq)) a (inj _ _ e)
    release := fun p hp => ⟨read p p,R.release p hp⟩
    shared := fun x y tx ty a => congrArg f (B.symm x y tx ty a)
    readPin := fun x p tx hp _ => congrArg f
      ((B.omitted x tx).pin p _ (placed B (marked hp)))
    different := fun x p q tx hp hq a b e => Tight.distinct L.core tx (B.omitted x tx)
      (kept tx hp a) (kept tx hq b) a b (inj _ _ e)
    rimLabel := fun x p tx hp adj border => nz
      (Tight.avoidsFrame L.core tx (B.omitted x tx) border adj (kept tx hp adj))
  },read,R⟩

end Strip.ReleasePair
