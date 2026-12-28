import Strip.Rigidity
import Strip.SideCount

/-!
# Paying for a dry middle row

Each occupied side gives a frame contact. At a lone side a vertical
contact on the next column supplies either a turn centred on the side
or an extra contact at the pin. In the remaining case the guarded
shift lemma leaves every pin covered horizontally.
-/

namespace Strip.DryPay

open Grid Prune Cells Cost Strip.Core Chart Band Allocation

variable {n : Nat} {w : Board n} {T : List (Point n)} {r z : Nat} {i j : Fin n}

private theorem rim (hi : (r,i) ∈ T) (side : ¬ Centre i) :
    Valid w T (.rim (r,i)) := by
  refine ⟨hi, ?_⟩
  unfold Centre at side
  simp only [Border]
  omega

private theorem plusExtra (hi : (r,i) ∈ T) (side : ¬ Centre i)
    (pin : Marked w (r,j)) (fee : 1 ≤ Angles.extra T (r,j)) :
    Pays w T r :=
  own (a := .rim (r,i)) (b := .extra (r,j)) (by intro h; cases h)
    (rim hi side) ⟨pin, fee⟩ rfl rfl

/-- A side contact with a vertical competitor can always be paid.
If any bend uses the side contact it belongs to the pin's row. -/
theorem beside (D : Data w T) (dry : Dry w T r) (hi : (r,i) ∈ T)
    (side : ¬ Centre i) (ij : Near i j) (rz : Next r z)
    (tz : (z,j) ∈ T) : Pays w T r := by
  have pin := pinNext dry hi ij
  by_cases bent : ∃ x ∈ Angles.bends T (r,j), x.2 = i
  · obtain ⟨x, member, same⟩ := bent
    apply own (a := .rim (r,i)) (b := .bend (r,j) x) (by intro h; cases h)
      (rim hi side) ⟨pin, member⟩ rfl
    simp [owner, same, side]
  apply plusExtra hi side pin
  apply Angles.isolated D.core hi tz (row r (nearFlip ij)) (col rz j)
    (diffCol z r (nearFlip ij))
  intro x hx
  constructor
  · intro eq
    apply bent
    exact ⟨x,hx,congrArg Prod.snd eq⟩
  · intro eq
    have same := congrArg Prod.snd eq
    change j = i at same
    unfold Near Next at ij
    omega

theorem pays (hn : 4 ≤ n) (modulus : n%3 ≠ 2) (D : Data w T) (dry : Dry w T r) (deep : Rigidity.Deep w r)
    (odd : w.length%2 = 1) : Pays w T r := by
  obtain ⟨a, ha, side⟩ := Rigidity.sideTree D dry deep odd
  apply Classical.byContradiction
  intro no
  have lone (b : Fin n) (hb : (r,b) ∈ T) (sb : ¬ Centre b) : b = a := by
    apply Classical.byContradiction
    intro ne
    apply no
    refine own (a := .rim (r,b)) (b := .rim (r,a)) ?_ (rim hb sb) (rim ha side) rfl rfl
    intro eq
    exact ne (congrArg Prod.snd (Token.rim.inj eq))
  have guarded (s : Nat) (rs : Next r s) : Guard T r s := by
    intro p q hp pq sq
    exact Classical.byContradiction (fun sp => no (beside D dry hp sp pq rs sq))
  have only (b : Fin n) (pin : Marked w (r,b)) (s : Nat) (rs : Next r s)
      (hit : (s,b) ∈ T) : False :=
    Rigidity.noFill D ⟨dry, rs, Rigidity.beside deep rs, guarded s rs⟩ pin hit
  obtain ⟨b, pin, fee⟩ := SideCount.repeated hn modulus D.core dry ha side lone only
  exact no (plusExtra ha side pin fee)

end Strip.DryPay
