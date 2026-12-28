import Strip.Shift
import Strip.Spine

/-!
# Propagation from one dry row to a full straight column

An extra tree above any pin would spread horizontally until it
reached a centre, contrary to the two-column shift theorem. If both
neighbouring rows obey the guard, each pin therefore has a horizontal
tree neighbour. A row with no side trees then reproduces its tree
columns all the way to both ends of the strip.
-/

namespace Strip.Rigidity

open Grid Prune Cells Cost Strip.Core Chart Band

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {y z : Nat} {i j : Fin n}

private theorem walk (Q : Nat → Prop) (lo hi a : Nat) (start : Q a)
    (low : lo ≤ a) (high : a ≤ hi)
    (step : ∀ r s, Q r → Next r s → lo ≤ s → s ≤ hi → Q s) :
    ∀ b, lo ≤ b → b ≤ hi → Q b := by
  have left (k : Nat) (h : lo+k ≤ a) : Q (a-k) := by
    induction k with
    | zero => exact start
    | succ k ih => exact step (a-k) _ (ih (by omega)) (Or.inr (by omega)) (by omega) (by omega)
  have right (k : Nat) (h : a+k ≤ hi) : Q (a+k) := by
    induction k with
    | zero => exact start
    | succ k ih => exact step (a+k) _ (ih (by omega)) (Or.inl rfl) (by omega) h
  intro b hb top
  by_cases le : b ≤ a
  · have h := left (a-b) (by omega)
    rwa [show a-(a-b) = b by omega] at h
  · have h := right (b-a) (by omega)
    rwa [show a+(b-a) = b by omega] at h

private theorem spread (Q : Fin n → Prop) (start : Q i)
    (step : ∀ a b, Q a → Near a b → Q b) (j : Fin n) : Q j := by
  let A := fun r : Nat => ∃ a : Fin n, a.val = r ∧ Q a
  have first : A i.val := ⟨i, rfl, start⟩
  have move (r s : Nat) (ar : A r) (rs : Next r s) (_lo : 0 ≤ s) (top : s ≤ n-1) :
      A s := by
    obtain ⟨a, rfl, qa⟩ := ar
    have hs : s < n := by omega
    exact ⟨⟨s,hs⟩, rfl, step a ⟨s,hs⟩ qa rs⟩
  obtain ⟨a, eq, qa⟩ := walk A 0 (n-1) i.val first (by omega) (by omega) move j.val
    (by omega) (by omega)
  exact (Fin.ext eq : a = j) ▸ qa

/-- Extra tree cells facing pins cannot occur anywhere in the row. -/
theorem noFill (D : Data w T) (R : Pair w T y z)
    (pin : Marked w (y,i)) (tree : (z,i) ∈ T) : False := by
  let F := fun j : Fin n => Marked w (y,j) ∧ (z,j) ∈ T
  have move (a b : Fin n) (full : F a) (ab : Near a b) : F b := by
    have ta := full.2
    obtain ⟨c, hc⟩ := full.1
    rcases R.dry.fill b with ⟨d, hd⟩ | tb
    · refine ⟨⟨d, hd⟩, ?_⟩
      have g := D.paint _ ta
      have cd : c ≠ d := by
        intro same
        exact g.edge _ _ (Or.inl ⟨c,hc⟩) (Or.inl ⟨d,hd⟩) (row y ab)
          ((g.pin _ _ hc).trans (same.trans (g.pin _ _ hd).symm))
      have cell := existsCell (w := w) (y := z) (by have h := R.mid.2; omega) b
      rcases Chart.inner D ta (row z ab) cell with ⟨e, he⟩ | mem
      · have choice := third D (D.pins _ _ hc) (D.pins _ _ hd) cd (D.pins _ _ he)
        rcases choice with eq | eq
        · subst e
          exact False.elim (diffRow R.step a b
            (Tight.pins D.core ta hc he (Core.flip (col R.step a)) (row z ab)))
        · exact False.elim (pinConflict D ta (row z ab) cell (Core.flip (col R.step b))
            hd (diffCol z y ab) ((g.pin _ _ he).trans eq))
      · exact List.mem_of_mem_erase mem
    · have ba := nearFlip ab
      have bc := R.guard b a tb ba ta
      have hit := (liftCentre D R.dry tb bc R.step).1
      exact False.elim (Shift.noLink D R ⟨ba, tb, hit, ta⟩)
  obtain ⟨k, tk⟩ := R.dry.someTree
  exact (D.core.sub _ tk).2 (spread F (i := i) ⟨pin,tree⟩ move k).1

def Deep (w : List (Pins n)) (y : Nat) : Prop := 2 ≤ y ∧ y+2 < w.length

theorem beside (h : Deep w y) (step : Next y z) : Mid w z := by
  unfold Deep at h
  unfold Next at step
  unfold Mid
  omega

theorem horizontal (D : Data w T) (dry : Dry w T y) (deep : Deep w y)
    (guard : ∀ r, Next y r → Guard T y r) (pin : Marked w (y,i)) :
    ∃ j, Near i j ∧ (y,j) ∈ T := by
  obtain ⟨q, tq, adj⟩ := D.core.dominates _ pin
  rcases splitTouch adj with ⟨r, yr, rfl⟩ | ⟨j, ij, rfl⟩
  · exact False.elim (noFill D ⟨dry, yr, beside deep yr, guard r yr⟩ pin tq)
  · exact ⟨j, ij, tq⟩

structure Straight (w : List (Pins n)) (T : List (Cell n)) (y : Nat) : Prop where
  dry : Dry w T y
  central : ∀ i, (y,i) ∈ T → Centre i
  cover : ∀ i, Marked w (y,i) → ∃ j, Near i j ∧ (y,j) ∈ T

theorem propagate (D : Data w T) (Y : Straight w T y) (yz : Next y z) (hz : Mid w z) :
    Straight w T z ∧ ∀ i, (z,i) ∈ T ↔ (y,i) ∈ T := by
  have pair : Pair w T y z := ⟨Y.dry, yz, hz, fun a _ ha _ _ => Y.central a ha⟩
  have same (a : Fin n) : (z,a) ∈ T ↔ (y,a) ∈ T := by
    constructor
    · intro hit
      exact (Y.dry.fill a).resolve_left (fun p => noFill D pair p hit)
    · intro hit
      exact (liftCentre D Y.dry hit (Y.central a hit) yz).1
  have contact (a : Fin n) (off : (z,a) ∉ T) : ∃ b, Near a b ∧ (z,b) ∈ T := by
    have pin := (Y.dry.fill a).resolve_right (fun h => off ((same a).mpr h))
    obtain ⟨b, near, base⟩ := Y.cover a pin
    exact ⟨b, near, (same b).mpr base⟩
  obtain ⟨k, tk⟩ := Y.dry.someTree
  refine ⟨⟨⟨hz, ?_, ?_, ⟨k, (same k).mpr tk⟩⟩,
    fun a hit => Y.central a ((same a).mp hit), ?_⟩, same⟩
  · intro a
    by_cases hit : (z,a) ∈ T
    · exact Or.inr hit
    obtain ⟨b, near, tb⟩ := contact a hit
    have inA := Chart.inner D tb (row z (nearFlip near)) (existsCell
      (by have h := hz.2; omega) a)
    exact ((Core.other D.core tb _).mp inA).1
  · intro a b ta ab tb
    exact Y.dry.sep a b ((same a).mp ta) ab ((same b).mp tb)
  · intro a pin
    exact contact a (fun hit => (D.core.sub _ hit).2 pin)

theorem even (D : Data w T) (Y : Straight w T y) : w.length % 2 = 0 := by
  obtain ⟨a, ha⟩ := Y.dry.someTree
  obtain ⟨lo, hi⟩ := Y.dry.mid
  let Q := fun r => Straight w T r ∧ (r,a) ∈ T
  have step (r s : Nat) (h : Q r) (adj : Next r s) (low : 1 ≤ s)
      (high : s ≤ w.length-2) : Q s := by
    have hz : Mid w s := ⟨low, by omega⟩
    obtain ⟨st, iffT⟩ := propagate D h.1 adj hz
    exact ⟨st, (iffT a).mpr h.2⟩
  have all := walk Q 1 (w.length-2) y ⟨Y,ha⟩ lo (by omega) step
  refine Spine.even D (by omega) a ?_ ?_
  · intro r hr
    by_cases mid : Mid w r
    · obtain ⟨p,q⟩ := mid
      exact (all r p (by omega)).2
    have edge : ∃ s, 1 ≤ s ∧ s ≤ w.length-2 ∧ Next s r := by
      unfold Mid at mid
      by_cases top : r = 0
      · exact ⟨1, by omega, by omega, Or.inr (by omega)⟩
      · exact ⟨w.length-2, by omega, by omega, Or.inl (by omega)⟩
    obtain ⟨s, p, q, sr⟩ := edge
    obtain ⟨st, hit⟩ := all s p q
    exact (liftCentre D st.dry hit (st.central a hit) sr).1
  · intro r p q x tx adj
    obtain ⟨st, hit⟩ := all r p (by omega)
    rcases splitTouch adj with ⟨_, _, rfl⟩ | ⟨b, ab, rfl⟩
    · rfl
    · exact False.elim (st.dry.sep a b hit ab tx)

/-- At odd heights each deep dry row has a side tree. -/
theorem sideTree (D : Data w T) (dry : Dry w T y) (deep : Deep w y)
    (odd : w.length%2 = 1) : ∃ i, (y,i) ∈ T ∧ ¬ Centre i := by
  apply Classical.byContradiction
  intro no
  have central (a : Fin n) (ta : (y,a) ∈ T) : Centre a :=
    Classical.byContradiction (fun side => no ⟨a,ta,side⟩)
  have guards : ∀ z, Next y z → Guard T y z := fun _ _ a _ h _ _ => central a h
  have ev := even D ⟨dry, central, fun _ => horizontal D dry deep guards⟩
  omega

end Strip.Rigidity
