import Strip.RowLedger
import Strip.UnitRow

/-!
# Seven consecutive rows of an actual critical layout

The inner five degrees use both vertical neighbours. At the two outer
rows the partial degree discards a nonnegative term. All fees and
horizontal exclusions are obtained from the original unshifted ledger.
-/

namespace Strip.RowWindow

open Grid Prune Cells RowLedger Incidence

set_option maxHeartbeats 1200000

variable {n a b c d y : Nat} {w : List (Pins n)} {T P F : List (Cell n)}

def Triple (a b c : Nat) : Prop :=
  (a+1=b ∧ b+1=c) ∨ (c+1=b ∧ b+1=a)

theorem atCol {i : Nat} (lo : 1 ≤ i) (hi : i ≤ n) :
    ∃ j : Fin n, j.val + 1 = i := ⟨⟨i-1,by omega⟩,by simp only; omega⟩

theorem bits (nd : T.Nodup) (a : Nat) : UnitRow.Bits n (X T a) :=
  ⟨outside T a 0 (.inl rfl), outside T a (n+1) (.inr (by omega)),
    fun i _ _ => bit nd a i⟩

theorem edge (nd : T.Nodup) (zero : row w T y = 0) :
    UnitRow.Edge n (X T y) := by
  have atSide (c : Nat) (side : c = 1 ∨ c = n) : X T y c = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨j,e,h⟩ := (seen _ _ _).mp pos
    apply (clean zero j).1 h
    simp only [Border]
    omega
  exact ⟨bits nd y,atSide 1 (.inl rfl),atSide n (.inr rfl)⟩

theorem full (T : List (Cell n)) (step : Triple a b c) (i : Fin n) :
    UnitRow.degree (X T a) (X T b) (X T c) (i.val+1) = TreeCount.degree T (b,i) := by
  have positive : b ≠ 0 := by unfold Triple at step; omega
  rw [RowLedger.four, if_neg positive,UnitRow.degree, Nat.add_sub_cancel]
  rcases step with ⟨hab,hbc⟩ | ⟨hcb,hba⟩
  · rw [show b-1 = a by omega,hbc]
  · rw [show b-1 = c by omega,hba,Nat.add_comm (X T a (i.val+1)) (X T c (i.val+1))]

theorem need (L : Layout w T P F) (many : 4 < countWord w)
    (step : Triple a b c) (zero : row w T b = 0)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) :
    1 ≤ UnitRow.degree (X T a) (X T b) (X T c) i := by
  obtain ⟨j,rfl⟩ := atCol lo hi
  rw [full T step]
  by_cases tree : (b,j) ∈ T
  · exact treeNeed L many tree
  · exact Nat.le_of_eq ((clean zero j).2 tree).symm

theorem maxFull (nd : T.Nodup)
    (step : Triple a b c) (zero : row w T b = 0)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) (pin : X T b i = 0) :
    UnitRow.degree (X T a) (X T b) (X T c) i ≤ 1 := by
  obtain ⟨j,rfl⟩ := atCol lo hi
  have nt : (b,j) ∉ T := by rw [← present nd,pin]; decide
  rw [full T step,(clean zero j).2 nt]
  exact Nat.le_refl 1

theorem maxOuter (nd : T.Nodup)
    (next : a+1 = b ∨ b+1 = a) (zero : row w T b = 0)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) (pin : X T b i = 0) :
    X T a i + X T b (i-1) + X T b (i+1) ≤ 1 := by
  obtain ⟨j,rfl⟩ := atCol lo hi
  have nt : (b,j) ∉ T := by rw [← present nd,pin]; decide
  have deg := (clean zero j).2 nt
  rw [RowLedger.four] at deg
  rw [Nat.add_sub_cancel, show j.val+1+1=j.val+2 by omega]
  rcases next with e | e
  · rw [if_neg (by omega : b ≠ 0), show b-1 = a by omega] at deg
    omega
  · rw [e] at deg
    omega

theorem spaced (L : Layout w T P F) (large : 4*n < countWord w)
    (step : Triple a b c) (left : row w T a = 0) (right : row w T c = 0)
    (i : Nat) (_lo : 1 ≤ i) (_hi : i < n) : X T b i + X T b (i+1) ≤ 1 := by
  have low : 0 < b := by unfold Triple at step; omega
  have pair : row w T (b-1) = 0 ∧ row w T (b+1) = 0 := by
    rcases step with ⟨ha,hc⟩ | ⟨hc,ha⟩
    · rwa [show b-1 = a by omega,hc,and_iff_right left]
    · rwa [show b-1 = c by omega,ha,and_iff_right right]
  have first := bit L.core.nd b i
  have second := bit L.core.nd b (i+1)
  by_cases both : 0 < X T b i ∧ 0 < X T b (i+1)
  · obtain ⟨j,e,h⟩ := (seen _ _ _).mp both.1
    obtain ⟨k,f,g⟩ := (seen _ _ _).mp both.2
    exact False.elim (separate L large low pair.1 pair.2 (by omega) h g)
  · omega

theorem side (L : Layout w T P F) (large : 4*n < countWord w)
    (many : 4 < countWord w) (s : Triple a b c) (t : Triple b c d)
    (near : row w T b = 0) (mid : row w T c = 0) (far : row w T d = 0) :
    UnitRow.Side n (X T a) (X T b) (X T c) (X T d) :=
  ⟨edge L.core.nd near, edge L.core.nd mid, edge L.core.nd far,
    need L many s near, need L many t mid,
    maxFull L.core.nd s near, maxFull L.core.nd t mid,
    maxOuter L.core.nd (by unfold Triple at t; omega) far, spaced L large t near far⟩

/-- The local hypotheses of the seven-row argument are consequences
of minimality and the six zero-charge rows. -/
theorem window (L : Layout w T P F) (large : 4*n < countWord w)
    (many : 4 < countWord w) (lo : 3 ≤ y)
    (u : row w T (y-1) = 0) (l : row w T (y-2) = 0) (z : row w T (y-3) = 0)
    (d : row w T (y+1) = 0) (r : row w T (y+2) = 0) (b : row w T (y+3) = 0) :
    UnitRow.Window n (X T y) (X T (y-1)) (X T (y-2)) (X T (y-3))
      (X T (y+1)) (X T (y+2)) (X T (y+3)) := by
  have center : Triple (y-1) y (y+1) := by unfold Triple; omega
  refine ⟨bits L.core.nd y,
    side L large many (by unfold Triple; omega) (by unfold Triple; omega) u l z,
    side L large many (by unfold Triple; omega) (by unfold Triple; omega) d r b,
    spaced L large center u d,?_⟩
  intro i li hi tree
  obtain ⟨j,rfl⟩ := atCol li hi
  rw [full T center]
  exact treeNeed L many ((present L.core.nd y j).mp tree)

theorem site (nd : T.Nodup) (lo : 0 < y) (hi : y+1 < w.length) (i : Fin n) :
    RowLedger.fee w T (y,i) =
    UnitRow.fee n (X T (y-1)) (X T y) (X T (y+1)) (i.val+1) := by
  have step : Triple (y-1) y (y+1) := by unfold Triple; omega
  simp only [RowLedger.fee,UnitRow.fee,present nd, full T step]
  by_cases tree : (y,i) ∈ T
  · rw [if_pos tree,if_pos tree]
    have side := Corners.rim_iff w (y,i)
    simp only [Border] at side
    cases e : Corners.rim w (y,i) <;> simp [e] at side ⊢ <;> omega
  · rw [if_neg tree,if_neg tree]

theorem charge_eq (nd : T.Nodup) (lo : 0 < y) (hi : y+1 < w.length) :
    row w T y = UnitRow.charge n (X T (y-1)) (X T y) (X T (y+1)) := by
  unfold row UnitRow.charge
  apply congrArg List.sum
  refine List.ext_getElem (by simp) ?_
  intro i h k
  rw [List.getElem_map, List.getElem_map,List.getElem_range, site nd lo hi]
  simp

/-- A single fee cannot be flanked by three clean rows on either side. -/
def IsolatedFree (m : Nat) (f : Nat → Nat) : Prop :=
  ∀ y, 3 ≤ y → y+3 < m → f (y-1) = 0 → f (y-2) = 0 → f (y-3) = 0 →
    f (y+1) = 0 → f (y+2) = 0 → f (y+3) = 0 → f y ≠ 1

theorem noOne18 {w : List (Pins 18)} {T P F : List (Cell 18)}
    (L : Layout w T P F) (many : 72 < countWord w) :
    IsolatedFree w.length (row w T) := by
  intro y lo hi u l z d r b
  have h := window L many (by omega) lo u l z d r b
  rw [charge_eq L.core.nd (by omega) (by omega)]
  exact UnitRow.not_one18 h

theorem noOne15 {w : List (Pins 15)} {T P F : List (Cell 15)}
    (L : Layout w T P F) (many : 60 < countWord w) :
    IsolatedFree w.length (row w T) := by
  intro y lo hi u l z d r b
  have h := window L many (by omega) lo u l z d r b
  rw [charge_eq L.core.nd (by omega) (by omega)]
  exact UnitRow.not_one15 h

theorem violation18 {w : List (Pins 18)} (h : (rect 18 3).minimal w)
    (high : 23 ≤ w.length) (over : 12*w.length < countWord w + 10) :
    ∃ T P F, Layout w T P F ∧ total w T ≤ 29 ∧ IsolatedFree w.length (row w T) := by
  obtain ⟨T,P,F,L,bound⟩ := heavy18 h high over
  exact ⟨T,P,F,L,bound,noOne18 L (by omega)⟩

theorem violation15 {w : List (Pins 15)} (h : (rect 15 3).minimal w)
    (high : 23 ≤ w.length) (over : 10*w.length < countWord w + 8) :
    ∃ T P F, Layout w T P F ∧ total w T ≤ 23 ∧ IsolatedFree w.length (row w T) := by
  obtain ⟨T,P,F,L,bound⟩ := heavy15 h high over
  exact ⟨T,P,F,L,bound,noOne15 L (by omega)⟩

end Strip.RowWindow
