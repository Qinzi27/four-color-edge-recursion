import Strip.ReachSide
import Strip.Outward
import Strip.SideCount

/-!
# The case of one occupied side at arbitrary width

When all pins have only horizontal contacts, a side centre, two pins
and the next centre are forced unless an extra contact can be used.
Connectivity extends the side by two rows. The extension forces an
inward turn. Its two possible orientations are excluded by Outward.
-/

namespace Strip.Single

open Grid Prune Cells Cost Strip.Core Chart Band

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {y z x : Nat} {i j k l : Fin n}

/-- The adjacent row has the same set of tree columns. All other cells
there touch a tree horizontally, so that row is dry as well. -/
private theorem copyRow (D : Data w T) (dry : Dry w T y)
    (yz : Next y z) (hz : Mid w z) (zi : (z,i) ∈ T)
    (lone : ∀ a, (y,a) ∈ T → ¬ Centre a → a = i)
    (only : ∀ a, Marked w (y,a) → ∀ s, Next y s → (s,a) ∉ T) :
    Dry w T z ∧ ∀ a, (z,a) ∈ T ↔ (y,a) ∈ T := by
  have same (a : Fin n) : (z,a) ∈ T ↔ (y,a) ∈ T := by
    constructor
    · intro hit
      exact (dry.fill a).resolve_left (fun p => only a p z yz hit)
    · intro hit
      by_cases ca : Centre a
      · exact (liftCentre D dry hit ca yz).1
      · rw [lone a hit ca]
        exact zi
  refine ⟨⟨hz, ?_, ?_, ⟨i, zi⟩⟩, same⟩
  · intro a
    by_cases hit : (z,a) ∈ T
    · exact Or.inr hit
    have pin := (dry.fill a).resolve_right (fun h => hit ((same a).mpr h))
    obtain ⟨p, hp, adj⟩ := D.core.dominates _ pin
    rcases splitTouch adj with ⟨s, ys, rfl⟩ | ⟨b, ab, rfl⟩
    · exact False.elim (only a pin s ys hp)
    · have tb := (same b).mpr hp
      have inside := Chart.inner D tb (row z (nearFlip ab))
        (existsCell (by have h := hz.2; omega) a)
      exact ((Core.other D.core tb _).mp inside).1
  · intro a b ta ab tb
    exact dry.sep a b ((same a).mp ta) ab ((same b).mp tb)

/-- Suppose a tree sees one palette colour towards the preceding row.
If that row has the other pin colour in the next column, then the
tree has to continue horizontally. -/
private theorem extendPin (D : Data w T) (xi : (x,i) ∈ T) (hx : Mid w x)
    (zx : Next z x) (ij : Near i j) {c d : Fin 4}
    (colour : D.L (x,i) (z,i) = c) (pc : Pal D c)
    (cd : c ≠ d) (mark : Placed w (z,j) d) : (x,j) ∈ T := by
  have cell := existsCell (w := w) (y := x) (by have h := hx.2; omega) j
  apply Chart.forced D xi (row x ij) cell
  intro pal
  rcases third D pc (D.pins _ _ mark) cd pal with eq | eq
  · have old : Here w (z,i) := by
      apply existsCell
      unfold Next at zx
      unfold Mid at hx
      omega
    exact diffRow zx i j (Chart.unique D xi (Core.flip (col zx i))
      (row x ij) old cell (colour.trans eq.symm))
  · exact pinConflict D xi (row x ij) cell (Core.flip (col zx j)) mark (diffCol x z ij) eq

/-- The side tree on the copied row sees the first pin colour along
the side, away from the original row. -/
private theorem firstTurn (D : Data w T) (yz : Next y z) (zx : Next z x) (xy : x ≠ y)
    (zi : (z,i) ∈ T) (xi : (x,i) ∈ T) (hx : Mid w x)
    (side : ¬ Centre i) (ij : Near i j)
    {c d : Fin 4} (yc : Placed w (y,j) c) (zd : Placed w (z,j) d) :
    (x,j) ∈ T := by
  have pc := D.pins _ _ yc
  have cd : c ≠ d := by
    intro eq
    have g := D.paint _ zi
    exact g.edge _ _ (Or.inl ⟨c,yc⟩) (Or.inl ⟨d,zd⟩) (col yz j)
      ((g.pin _ _ yc).trans (eq.trans (g.pin _ _ zd).symm))
  have label : D.L (z,i) (x,i) = c := by
    obtain ⟨q, adj, hq, eq⟩ := Chart.source D zi pc
    rcases splitTouch adj with ⟨s, zs, rfl⟩ | ⟨b, ib, rfl⟩
    · have which : s = y ∨ s = x := by unfold Next at yz zx zs; omega
      rcases which with rfl | rfl
      · exact False.elim (pinConflict D zi adj hq (row _ ij) yc (diffCol _ _ ij) eq)
      · exact eq
    · have same : b = j := by
        apply Fin.ext
        unfold Near Next at ij ib
        unfold Centre at side
        omega
      subst b
      exact False.elim (cd (eq.symm.trans ((D.paint _ zi).pin _ _ zd)))
  exact extendPin D xi hx zx ij ((D.rev _ _ xi zi (Core.flip (col zx i))).trans label) pc cd zd

/-- Two adjacent pins propagate the newly forced tree to the second pin. -/
private theorem follow (D : Data w T) (zx : Next z x) (hx : Mid w x)
    (xj : (x,j) ∈ T) (jk : Near j k)
    {c d : Fin 4} (hc : Placed w (z,j) c) (hd : Placed w (z,k) d) :
    (x,k) ∈ T := by
  have g := D.paint _ xj
  have cd : c ≠ d := by
    intro eq
    exact g.edge _ _ (Or.inl ⟨c,hc⟩) (Or.inl ⟨d,hd⟩) (row z jk)
      ((g.pin _ _ hc).trans (eq.trans (g.pin _ _ hd).symm))
  exact extendPin D xj hx zx jk (g.pin _ _ hc) (D.pins _ _ hc) cd hd

set_option maxHeartbeats 2000000 in
/-- One occupied side and horizontal-only coverage force a spare
contact. The side branch proof works in either orientation. -/
theorem repeated (D : Data w T) (hn : 4 ≤ n) (dry : Dry w T y)
    (deep : Rigidity.Deep w y) (hi : (y,i) ∈ T) (side : ¬ Centre i)
    (lone : ∀ a, (y,a) ∈ T → ¬ Centre a → a = i)
    (only : ∀ a, Marked w (y,a) → ∀ s, Next y s → (s,a) ∉ T) :
    ∃ a, Marked w (y,a) ∧ 1 ≤ Angles.extra T (y,a) := by
  -- The congruence proof is short and independent of connectivity here.
  by_cases mod3 : n%3 = 2
  case neg => exact SideCount.repeated hn mod3 D.core dry hi side lone only
  have first : ∃ j k l : Fin n,
      (i.val = 0 ∧ j.val = 1 ∧ k.val = 2 ∧ l.val = 3) ∨
      (i.val = n-1 ∧ j.val = n-2 ∧ k.val = n-3 ∧ l.val = n-4) := by
    unfold Centre at side
    by_cases left : i.val = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, Or.inl ⟨left,rfl,rfl,rfl⟩⟩
    · exact ⟨⟨n-2, by omega⟩, ⟨n-3, by omega⟩, ⟨n-4, by omega⟩,
        Or.inr ⟨by omega,rfl,rfl,rfl⟩⟩
  obtain ⟨j,k,l,order⟩ := first
  have ij : Near i j := by unfold Near Next; omega
  have jk : Near j k := by unfold Near Next; omega
  have kl : Near k l := by unfold Near Next; omega
  have ki : k ≠ i := by omega
  have li : l ≠ i := by omega
  have orient : (i.val < k.val ∧ k.val < l.val) ∨
      (l.val < k.val ∧ k.val < i.val) := by omega
  by_cases tk : (y,k) ∈ T
  · exact SideCount.overlap D.core dry only i j k hi tk ij (nearFlip jk) ki
  have pk := (dry.fill k).resolve_right tk
  obtain ⟨p, hp, adj⟩ := D.core.dominates _ pk
  have tl : (y,l) ∈ T := by
    rcases splitTouch adj with ⟨s, ys, rfl⟩ | ⟨b, kb, rfl⟩
    · exact False.elim (only k pk s ys hp)
    · have bj : b ≠ j := fun eq => dry.sep i j hi ij (eq ▸ hp)
      have bl : b = l := by
        apply Fin.ext
        unfold Near Next at jk kl kb
        omega
      exact bl ▸ hp
  have cl : Centre l := Classical.byContradiction (fun h => li (lone l tl h))
  obtain ⟨z, x, yz, zx, xy, zi, xi, hx⟩ :=
    ReachSide.extend D dry deep hi side ⟨l,tl,li⟩ only
  have hz := Rigidity.beside deep yz
  obtain ⟨copy, same⟩ := copyRow D dry yz hz zi lone only
  obtain ⟨c, yc⟩ := pinNext dry hi ij
  obtain ⟨d, zd⟩ := pinNext copy zi ij
  have xj := firstTurn D yz zx xy zi xi hx side ij yc zd
  have zl := (same l).mpr tl
  obtain ⟨e, ze⟩ := pinNext copy zl (nearFlip kl)
  have xk := follow D zx hx xj jk zd ze
  have xl := (liftCentre D copy zl cl zx).1
  have alone (b : Fin n) (hit : (z,b) ∈ T) (s : ¬ Centre b) : b = i :=
    lone b ((same b).mp hit) s
  have back (a : Fin n) (ka : Near k a) (al : a ≠ l) : (z,a) ∉ T := by
    have eq : a = j := by
      apply Fin.ext
      unfold Near Next at ka kl jk
      omega
    subst a
    exact copy.sep i j zi ij
  exact False.elim (Outward.block D copy zx hx
    ⟨nearFlip kl, zl, xl, xk⟩ cl i alone back orient)

end Strip.Single
