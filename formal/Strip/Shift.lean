import Strip.Band

/-!
# A two-column shift replaces the filled-interval count

The first cell of an ordered pair lies over a tree centre and the
second lies over a pin. A non-palette edge between them forces the
same ordered configuration two columns farther in the same direction.
-/

namespace Strip.Shift

open Grid Prune Cells Cost Strip.Core Chart Band

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {y z t : Nat} {i j k : Fin n}

structure Link (T : List (Cell n)) (y z : Nat) (i j : Fin n) : Prop where
  near : Near i j
  base : (y,i) ∈ T
  fromTree : (z,i) ∈ T
  toTree : (z,j) ∈ T

def Run (D : Data w T) (y z : Nat) (i j : Fin n) : Prop :=
  Link T y z i j ∧ ¬ Pal D (D.L (z,i) (z,j))

private theorem noUpPair (D : Data w T) (E : Link T y z i j)
    (zt : Next z t) (ti : (t,i) ∈ T) (tj : (t,j) ∈ T) : False :=
  square D.core E.fromTree E.toTree ti tj (row z E.near) (col zt i)
    (col zt j) (row t E.near) (diffRow zt i j) (diffRow zt j i)

/-- If the edge has a palette colour then its pin-side end sees
both palette colours, forcing a tree above it. A square is impossible,
so the centre sends its other absent colour along the opposite edge. -/
theorem turnAt (D : Data w T) (R : WeakPair w T y z) (E : Link T y z i j)
    (ci : Centre i)
    (yes : Pal D (D.L (z,i) (z,j))) :
    ∃ k, Near i k ∧ k ≠ j ∧ Run D y z i k := by
  obtain ⟨t, zt, ty, ht⟩ := beyond y R.mid
  obtain ⟨c, pin⟩ := pinNext R.dry E.base E.near
  have down : D.L (z,j) (y,j) = c := (D.paint _ E.toTree).pin _ _ pin
  have left : Pal D (D.L (z,j) (z,i)) := by
    rw [D.rev _ _ E.toTree E.fromTree (Core.flip (row z E.near))]
    exact yes
  have ne : D.L (z,j) (z,i) ≠ c := by
    intro eq
    apply diffRow (nextFlip R.step) i j
    exact Chart.unique D E.toTree (Core.flip (row z E.near)) (Core.flip (col R.step j))
      (D.core.sub _ E.fromTree).1 (here pin) (eq.trans down.symm)
  have tj : (t,j) ∈ T := by
    apply forced D E.toTree (col zt j) (existsCell ht j)
    intro pal
    rcases third D left (D.pins _ _ pin) ne pal with a | b
    · exact diffRow (nextFlip zt) j i (Chart.unique D E.toTree (col zt j)
        (Core.flip (row z E.near)) (existsCell ht j) (D.core.sub _ E.fromTree).1 a)
    · have eq := Chart.unique D E.toTree (col zt j) (Core.flip (col R.step j))
        (existsCell ht j) (here pin) (b.trans down.symm)
      exact ty (congrArg Prod.fst eq)
  obtain ⟨q, tq, adj, off, skip⟩ :=
    spare D E.fromTree (insideCell R.mid ci) (D.L (z,i) (y,i))
  rcases splitTouch adj with ⟨r, zr, rfl⟩ | ⟨k, ik, rfl⟩
  · have ry : r ≠ y := by intro eq; subst r; exact skip rfl
    have yz := R.step
    have rt : r = t := by unfold Next at zr zt yz; omega
    subst r
    exact False.elim (noUpPair D E zt tq tj)
  · have kj : k ≠ j := by intro eq; subst k; exact off yes
    exact ⟨k, ik, kj, ⟨ik, E.base, E.fromTree, tq⟩, off⟩

theorem turn (D : Data w T) (R : Pair w T y z) (E : Link T y z i j)
    (yes : Pal D (D.L (z,i) (z,j))) :
    ∃ k, Near i k ∧ k ≠ j ∧ Run D y z i k :=
  turnAt D ⟨R.dry, R.step, R.mid⟩ E (R.guard _ _ E.base E.near E.toTree) yes

private theorem altColour (D : Data w T) {c : Fin 4} (hc : Pal D c) :
    ∃ d, Pal D d ∧ c ≠ d := by
  rcases hc with rfl | rfl
  · exact ⟨D.b, Or.inr rfl, D.ab⟩
  · exact ⟨D.a, Or.inl rfl, Ne.symm D.ab⟩

/-- In a run the centre must see the other pin colour vertically,
on the side opposite the dry row. -/
private theorem across (D : Data w T) (R : WeakPair w T y z) (ci : Centre i)
    (E : Run D y z i j) (zt : Next z t) (ty : t ≠ y)
    {c d : Fin 4} (pin : Placed w (y,j) c) (hd : Pal D d) (cd : c ≠ d) :
    D.L (z,i) (t,i) = d := by
  have back := (liftCentre D R.dry E.1.base ci R.step).2
  obtain ⟨q, adj, hq, eq⟩ := source D E.1.fromTree hd
  rcases splitTouch adj with ⟨r, zr, rfl⟩ | ⟨k, ik, rfl⟩
  · have ry : r ≠ y := by
      intro equal
      subst r
      apply back
      rw [D.rev _ _ E.1.base E.1.fromTree (col R.step i), eq]
      exact hd
    have yz := R.step
    have rt : r = t := by unfold Next at zr zt yz; omega
    subst r
    exact eq
  · have kj : k ≠ j := by intro equal; subst k; exact E.2 (eq.symm ▸ hd)
    have mark := otherPin D R.dry E.1.base E.1.near ik kj pin hd cd
    exact False.elim (pinConflict D E.1.fromTree adj hq (Core.flip (col R.step k)) mark
      (diffCol z y ik) eq)

/-- The pin-side tree now needs that same colour elsewhere. It must
step horizontally to a centre. Turning there gives a new run. -/
theorem forwardBase (D : Data w T) (R : WeakPair w T y z) (E : Run D y z i j)
    (ci : Centre i) :
    ∃ k, Near j k ∧ k ≠ i ∧ (y,k) ∈ T ∧ Pal D (D.L (z,j) (z,k)) := by
  obtain ⟨t, zt, ty, ht⟩ := beyond y R.mid
  obtain ⟨c, pin⟩ := pinNext R.dry E.1.base E.1.near
  obtain ⟨d, hd, cd⟩ := altColour D (D.pins _ _ pin)
  have ip := across D R ci E zt ty pin hd cd
  have stop := Chart.parallel D E.1.fromTree E.1.toTree (row z E.1.near)
    (col zt i) (col zt j) (row t E.1.near) (existsCell ht i) (existsCell ht j)
    (diffRow zt i j) (diffRow zt j i)
  obtain ⟨q, adj, hq, eq⟩ := source D E.1.toTree hd
  rcases splitTouch adj with ⟨r, zr, rfl⟩ | ⟨k, jk, rfl⟩
  · have yz := R.step
    have which : r = y ∨ r = t := by unfold Next at yz zt zr; omega
    rcases which with rfl | rfl
    · exact False.elim (cd (((D.paint _ E.1.toTree).pin _ _ pin).symm.trans eq))
    · exact False.elim (stop (ip.trans eq.symm))
  · have ki : k ≠ i := by
      intro same
      subst k
      apply E.2
      rw [D.rev _ _ E.1.fromTree E.1.toTree (row z E.1.near), eq]
      exact hd
    have tk : (y,k) ∈ T := by
      rcases R.dry.fill k with ⟨a, mark⟩ | hit
      · have ac : a ≠ c := by
          intro same
          subst a
          have paint := D.paint _ E.1.base
          exact paint.edge _ _ (Or.inl ⟨c, pin⟩) (Or.inl ⟨c, mark⟩) (row y jk)
            ((paint.pin _ _ pin).trans (paint.pin _ _ mark).symm)
        have ad := (third D (D.pins _ _ pin) hd cd (D.pins _ _ mark)).resolve_left ac
        subst a
        exact False.elim (pinConflict D E.1.toTree adj hq (Core.flip (col R.step k))
          mark (diffCol z y jk) eq)
      · exact hit
    exact ⟨k, jk, ki, tk, eq.symm ▸ hd⟩

theorem advance (D : Data w T) (R : Pair w T y z) (E : Run D y z i j) :
    ∃ k l, Near j k ∧ k ≠ i ∧ Near k l ∧ l ≠ j ∧ Run D y z k l := by
  have ci := R.guard i j E.1.base E.1.near E.1.toTree
  obtain ⟨k, jk, ki, tk, pal⟩ := forwardBase D ⟨R.dry, R.step, R.mid⟩ E ci
  have ck := R.guard k j tk (nearFlip jk) E.1.toTree
  have zk := (liftCentre D R.dry tk ck R.step).1
  have yes : Pal D (D.L (z,k) (z,j)) := by
    rw [D.rev _ _ zk E.1.toTree (Core.flip (row z jk))]
    exact pal
  obtain ⟨l, kl, lj, run⟩ := turn D R ⟨nearFlip jk, tk, zk, E.1.toTree⟩ yes
  exact ⟨k, l, jk, ki, kl, lj, run⟩

private def room (i j : Fin n) : Nat :=
  if i.val < j.val then n-j.val else j.val

private theorem shorter {l : Fin n} (ij : Near i j) (jk : Near j k) (ki : k ≠ i)
    (kl : Near k l) (lj : l ≠ j) : room k l < room i j := by
  unfold Near Next at ij jk kl
  unfold room
  split <;> split <;> omega

theorem noRun (D : Data w T) (R : Pair w T y z) (E : Run D y z i j) : False := by
  have none (m : Nat) : ∀ a b : Fin n, room a b = m → Run D y z a b → False := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b size run
      obtain ⟨c, d, bc, ca, cd, db, fresh⟩ := advance D R run
      have lt := shorter run.1.near bc ca cd db
      exact ih (room c d) (by omega) c d rfl fresh
  exact none _ i j rfl E

theorem noLink (D : Data w T) (R : Pair w T y z) (E : Link T y z i j) : False := by
  by_cases on : Pal D (D.L (z,i) (z,j))
  · obtain ⟨_, _, _, run⟩ := turn D R E on
    exact noRun D R run
  · exact noRun D R ⟨E, on⟩

end Strip.Shift
