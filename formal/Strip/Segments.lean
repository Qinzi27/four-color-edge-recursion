import Strip.Allocation

/-!
# Two separate payments on a row with a horizontal tree edge

Starting along an edge in either direction, keep going until there is
only one horizontal tree neighbour. At a side column use the frame. At
an interior column an absent colour avoiding the unique horizontal
label forces a vertical edge and hence a right angle. Each payment
retains the column of its endpoint.
-/

namespace Strip.Segments

open Grid Prune Band Allocation

variable {n : Nat} {w : Board n} {T : List (Point n)} {r : Nat} {i j : Fin n}

private def EndAt (T : List (Point n)) (r : Nat) (i : Fin n) : Prop :=
  (r,i) ∈ T ∧ ∃ j, (r,j) ∈ T ∧ Near i j ∧
    ∀ k, (r,k) ∈ T → Near i k → k = j

private def rank (rev : Bool) (a : Fin n) : Nat :=
  if rev then n-1 - a.val else a.val

private theorem lower (rev : Bool) (a b c : Fin n)
    (ac : Near a c) (different : c ≠ b)
    (order : rank rev a + 1 = rank rev b) :
    rank rev c + 1 = rank rev a := by
  have ne : c.val ≠ b.val := fun eq => different (Fin.ext eq)
  unfold Near Next at ac
  cases rev with
  | false =>
    change a.val + 1 = b.val at order
    change c.val + 1 = a.val
    omega
  | true =>
    change n-1 - a.val + 1 = n-1 - b.val at order
    change n-1 - c.val + 1 = n-1 - a.val
    omega

/-- Walk away from j, measuring distance to the chosen side. -/
private theorem endpoint (rev : Bool) (hi : (r,i) ∈ T) (hj : (r,j) ∈ T)
    (ij : Near i j) (dir : rank rev i + 1 = rank rev j) :
    ∃ a, EndAt T r a ∧ rank rev a ≤ rank rev i := by
  have walk (d : Nat) : ∀ a b : Fin n, rank rev a = d →
      (r,a) ∈ T → (r,b) ∈ T → Near a b → rank rev a + 1 = rank rev b →
      ∃ p, EndAt T r p ∧ rank rev p ≤ d := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a b atRank ha hb ab order
      by_cases more : ∃ c, (r,c) ∈ T ∧ Near a c ∧ c ≠ b
      · obtain ⟨c, hc, ac, ne⟩ := more
        have step := lower rev a b c ac ne order
        obtain ⟨p, hp, small⟩ :=
          ih (rank rev c) (by omega) c a rfl hc ha (nearFlip ac) step
        exact ⟨p, hp, by omega⟩
      · refine ⟨a, ⟨ha, b, hb, ab, ?_⟩, by omega⟩
        intro c hc ac
        exact Classical.byContradiction (fun ne => more ⟨c, hc, ac, ne⟩)
  exact walk (rank rev i) i j rfl hi hj ij dir

private def position : Token n → Fin n
  | .rim x => x.2
  | .bend _ x => x.2
  | .extra x => x.2
  | .loose x _ => x.2

private theorem charge (D : Chart.Data w T) (mid : Mid w r) (atEnd : EndAt T r i) :
    ∃ t : Token n, Valid w T t ∧ owner w T t = r ∧ position t = i := by
  obtain ⟨hi, j, hj, ij, only⟩ := atEnd
  by_cases ci : Centre i
  · obtain ⟨p, hp, adj, _, avoid⟩ :=
      Chart.spare D hi (insideCell mid ci) (D.L (r,i) (r,j))
    rcases splitTouch adj with ⟨s, rs, rfl⟩ | ⟨k, ik, rfl⟩
    · have bend : (r,i) ∈ Angles.bends T (s,j) :=
        Angles.fromArms hi hj hp rfl rfl ij rs
      refine ⟨Token.bend (s,j) (r,i), ⟨Angles.opposite D.core bend, bend⟩, ?_, rfl⟩
      simp [owner, ci]
    · have eq := only k hp ik
      subst k
      exact False.elim (avoid rfl)
  · have side : Border w (r,i) := by
      unfold Centre at ci
      simp only [Border]
      omega
    exact ⟨Token.rim (r,i), ⟨hi, side⟩, rfl, rfl⟩

private theorem forward (D : Chart.Data w T) (mid : Mid w r)
    (hi : (r,i) ∈ T) (hj : (r,j) ∈ T) (ij : i.val+1 = j.val) : Pays w T r := by
  have near : Near i j := Or.inl ij
  obtain ⟨a, ha, left⟩ := endpoint false hi hj near ij
  have rev : rank true j + 1 = rank true i := by
    change n-1 - j.val + 1 = n-1 - i.val
    omega
  obtain ⟨b, hb, right⟩ := endpoint true hj hi (nearFlip near) rev
  change a.val ≤ i.val at left
  change n-1 - b.val ≤ n-1 - j.val at right
  have ne : a ≠ b := by
    intro eq
    have same := congrArg Fin.val eq
    omega
  obtain ⟨x, vx, ox, px⟩ := charge D mid ha
  obtain ⟨y, vy, oy, py⟩ := charge D mid hb
  refine own ?_ vx vy ox oy
  intro eq
  exact ne (px.symm.trans ((congrArg position eq).trans py))

theorem pays (D : Chart.Data w T) (mid : Band.Mid w r)
    (edge : ∃ i j : Fin n, (r,i) ∈ T ∧ (r,j) ∈ T ∧ Band.Near i j) :
    Pays w T r := by
  obtain ⟨a, b, ha, hb, ab⟩ := edge
  exact ab.elim (forward D mid ha hb) (forward D mid hb ha)

end Strip.Segments
