import Strip.EndPatterns

/-!
# Recovering ordinary clean rows

The pin contribution in the sharp account omits the opposite bends.
Each omitted bend has a paid tree vertex on one of the two adjacent
rows. Thus a band of three zero sharp rows is clean at its centre.
For three standard rows the same conclusion follows directly by
counting the four possible neighbours.
-/

namespace Strip.FreeRows

open Grid Prune Cells TreeCount Corners CornerGrid Incidence RowLedger
  AngleLower VerticalEnds

variable {w : Board} {T P F : Sites} {y : Nat}

private theorem sumZero (f : Fin 18 → Nat) (h : ∀ c, f c = 0) (s : List (Fin 18)) :
    (s.map f).sum = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [List.map_cons,List.sum_cons,h x,ih]

/-- At the vertex of a bend both degrees are positive. -/
theorem paid (L : Layout w T P F) {x z : Cell 18} (bend : x ∈ Angles.bends T z) :
    0 < TurnFee.sharp w T x := by
  obtain ⟨r,j⟩ := x
  obtain ⟨s,i⟩ := z
  obtain ⟨t,vert,horiz,a,b⟩ := Angles.mem_bends.mp bend
  dsimp only [Angles.rowArm,Angles.colArm] at vert horiz a b
  have u : 0 < degV T (r,j) := by
    dsimp only [degV]
    have hit := (present L.core.nd s j).mpr a
    rcases vert with e | e
    · rw [e]
      omega
    · rw [if_neg (by omega : r ≠ 0),show r-1=s by omega]
      omega
  have v : 0 < degH T (r,j) := by
    dsimp only [degH]
    have hit := (present L.core.nd r i).mpr b
    rcases horiz with e | e
    · rw [show j.val+2=i.val+1 by omega]
      omega
    · rw [← e]
      omega
  rw [TurnFee.sharp,if_pos t]
  unfold surplus
  repeat' first | omega | split

theorem zero (L : Layout w T P F) (low : 0 < y) (up : y+1 < w.length)
    (free : ∀ r, y-1 ≤ r → r ≤ y+1 → ∀ c : Fin 18, TurnFee.sharp w T (r,c) = 0) :
    RowLedger.row w T y = 0 := by
  have mid : y < w.length := by omega
  have step : y-1+1 = y := Nat.sub_add_cancel low
  apply sumZero
  intro c
  have core := free y (by omega) (by omega) c
  by_cases t : (y,c) ∈ T
  · rw [fee,if_pos t]
    rw [TurnFee.sharp,if_pos t] at core
    omega
  have no : (Angles.bends T (y,c)).length = 0 := by
    by_cases pos : 0 < (Angles.bends T (y,c)).length
    · obtain ⟨⟨r,j⟩,turn⟩ := List.length_pos_iff_exists_mem.mp pos
      have due := paid L turn
      have near := (Angles.mem_bends.mp turn).2.1
      dsimp only at near
      have z := free r (by omega) (by omega) j
      omega
    · omega
  rw [TurnFee.sharp,if_neg t,Angles.extra,no,Nat.sub_zero] at core
  rw [fee,if_neg t]
  exact core

private theorem standard (nd : T.Nodup)
    (centres : ∀ i : Fin 18, (y,i) ∈ T ↔ i.val % 3 = 1)
    (k : Nat) (bound : k ≤ 19) : X T y k = if k%3 = 2 then 1 else 0 := by
  split
  · let i : Fin 18 := ⟨k-1,by omega⟩
    have e : i.val+1 = k := by dsimp only [i]; omega
    have mem := (centres i).mpr (by omega)
    exact e ▸ (present nd y i).mpr mem
  · by_cases pos : 0 < X T y k
    · obtain ⟨i,e,t⟩ := (seen _ _ _).mp pos
      have h := (centres i).mp t
      omega
    · omega

theorem vertical (L : Layout w T P F) (low : 0 < y) (up : y+1 < w.length)
    (centres : ∀ r, y-1 ≤ r → r ≤ y+1 → ∀ c : Fin 18, (r,c) ∈ T ↔ c.val % 3 = 1) :
    RowLedger.row w T y = 0 := by
  have prev := centres (y-1) (by omega) (by omega)
  have mid := centres y (by omega) (by omega)
  have next := centres (y+1) (by omega) (by omega)
  apply sumZero
  intro c
  by_cases t : (y,c) ∈ T
  · have ct := (mid c).mp t
    have off : rim w (y,c) = false := by simp [rim]; omega
    rw [fee,if_pos t,off]
    rfl
  have ct : c.val%3 ≠ 1 := mt (mid c).mpr t
  have deg : degree T (y,c) = 1 := by
    rw [RowLedger.four,if_neg (Nat.ne_of_gt low),
      standard L.core.nd prev _ (by omega),standard L.core.nd next _ (by omega),
      standard L.core.nd mid _ (by omega),standard L.core.nd mid _ (by omega)]
    repeat' first | omega | split
  rw [fee,if_neg t,deg]
  rfl

end Strip.FreeRows
