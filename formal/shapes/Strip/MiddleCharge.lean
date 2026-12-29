import Strip.EndPatterns

/-!
# Paid intervals in the middle of a width-18 board

Take disjoint intervals of d rows starting at row 11. With zero-based
rows the selected sites all lie below the index 11 + d*k. Thus no site
is counted in either end, even when the middle has exactly d*k rows.
-/
namespace Strip.MiddleCharge
open Grid Prune Cells CornerGrid Incidence SevenCornerGrid

variable {w : Board} {T P F : Sites}

private theorem select (d p k : Nat) (fit : 22 + d*k ≤ w.length)
    (hit : ∀ a, 11 ≤ a → a+d+11 ≤ w.length →
      ∃ s : Sites, s.Nodup ∧ (∀ z ∈ s, a ≤ z.1 ∧ z.1 < a+d) ∧
        p ≤ SixCuts.bill w T s) :
    ∃ s : Sites, s.Nodup ∧ (∀ z ∈ s, 11 ≤ z.1 ∧ z.1 < 11 + d*k) ∧
      p*k ≤ SixCuts.bill w T s := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at fit
    obtain ⟨s,nd,range,pay⟩ := ih (by omega)
    obtain ⟨t,nt,window,unit⟩ := hit (11 + d*k) (by omega) (by omega)
    rw [Nat.mul_succ, Nat.mul_succ]
    refine ⟨s ++ t, List.nodup_append.mpr ⟨nd,nt,?_⟩, ?_, ?_⟩
    · rintro x hx y hy rfl
      exact Nat.not_lt_of_ge (window _ hy).1 (range _ hx).2
    · intro z mem
      rcases List.mem_append.mp mem with h | h
      · have hz := range z h
        omega
      · have hz := window z h
        omega
    · rw [SixCuts.append]
      exact Nat.add_le_add pay unit

/-- The selected sites need not be tree vertices. The sharp bound applies
to any duplicate-free list of sites lying on the board. -/
private theorem blocks (L : Layout w T P F) (big : 23 ≤ w.length) (d p k : Nat)
    (fit : 22 + d*k ≤ w.length)
    (hit : ∀ a, 11 ≤ a → a+d+11 ≤ w.length →
      ∃ s : Sites, s.Nodup ∧ (∀ z ∈ s, a ≤ z.1 ∧ z.1 < a+d) ∧
        p ≤ SixCuts.bill w T s) :
    CapEndCost.cost w T false + CapEndCost.cost w T true + p*k ≤ RowLedger.total w T + 2 := by
  obtain ⟨s,nd,range,pay⟩ := select d p k fit hit
  have distinct : (corners w.length ++ s).Nodup := by
    refine List.nodup_append.mpr ⟨disjoint big,nd,?_⟩
    rintro z mem y hy rfl
    have hz := range z hy
    rcases List.mem_append.mp mem with h | h <;>
      obtain ⟨i,lo,hi,e⟩ := CapEndCost.rowOfSide h <;>
      simp only [yAt, Bool.false_eq_true, ↓reduceIte] at e <;> omega
  have valid (z : Cell 18) (mem : z ∈ corners w.length ++ s) : z.1 < w.length := by
    rcases List.mem_append.mp mem with h | h
    · exact here big z h
    · have hz := range z h
      omega
  have full : SixCuts.bill w T (corners w.length ++ s) ≤ RowLedger.total w T + 2 :=
    TurnFee.sharpBound L _ distinct valid
  rw [SixCuts.append,corners,SixCuts.append] at full
  exact Nat.le_trans (Nat.add_le_add_left pay _) full

/-- One positive site per interval of the prescribed length. -/
theorem manyWidth (L : Layout w T P F) (big : 23 ≤ w.length) (k d : Nat)
    (pos : 0 < d) (fit : 22 + d*k ≤ w.length)
    (hit : ∀ a, 11 ≤ a → a+d+11 ≤ w.length →
      ∃ r, a ≤ r ∧ r < a+d ∧ ∃ c : Fin 18, 0 < TurnFee.sharp w T (r,c)) :
    CapEndCost.cost w T false + CapEndCost.cost w T true + k ≤ RowLedger.total w T + 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have once := blocks L big (n+1) 1 k fit
  rw [Nat.one_mul] at once
  apply once
  intro a lo hi
  obtain ⟨r,hr,lt,c,pay⟩ := hit a lo hi
  refine ⟨[(r,c)], by simp, ?_, ?_⟩
  · intro z h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hr,lt⟩
  · simpa [SixCuts.bill] using pay

/-- Specialization to ten-row intervals. -/
theorem many (L : Layout w T P F) (big : 23 ≤ w.length) (k : Nat)
    (fit : 22 + 10*k ≤ w.length)
    (hit : ∀ a, 11 ≤ a → a+10+11 ≤ w.length →
      ∃ r, a ≤ r ∧ r < a+10 ∧ ∃ c : Fin 18, 0 < TurnFee.sharp w T (r,c)) :
    CapEndCost.cost w T false + CapEndCost.cost w T true + k ≤ RowLedger.total w T + 2 :=
  manyWidth L big k 10 (by decide) fit hit

/-- Two units in each of two disjoint thirteen-row intervals. A repeated
site contributes only its own charge and is included exactly once. -/
theorem two (L : Layout w T P F) (big : 48 ≤ w.length)
    (hit : ∀ a, 11 ≤ a → a+13+11 ≤ w.length →
      ∃ x : Cell 18, a ≤ x.1 ∧ x.1 < a+13 ∧
      ∃ z : Cell 18, a ≤ z.1 ∧ z.1 < a+13 ∧
        2 ≤ TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z)) :
    CapEndCost.cost w T false + CapEndCost.cost w T true + 4 ≤ RowLedger.total w T + 2 := by
  apply blocks L (by omega) 13 2 2 big
  intro a lo hi
  obtain ⟨x,lx,hx,z,lz,hz,pay⟩ := hit a lo hi
  by_cases e : z = x
  · refine ⟨[x], by simp, ?_, ?_⟩
    · intro y h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨lx,hx⟩
    · simpa [SixCuts.bill,e] using pay
  · refine ⟨[x,z], by simp [Ne.symm e], ?_, ?_⟩
    · intro y h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨lx,hx⟩
      obtain rfl := List.mem_singleton.mp h
      exact ⟨lz,hz⟩
    · simpa [SixCuts.bill,e] using pay

end Strip.MiddleCharge
