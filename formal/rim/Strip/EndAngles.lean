import Strip.AngleLower
import Strip.EndExtra

/-!
# Trade between row occupancy and global right angles

For each selected tree cell on one row, either its column contributes
two vertical endpoints or the cell has no vertical neighbour. In the
second case the horizontal degree plus local surplus is exactly two.
The row need not be on the rim for this argument.
-/

namespace Strip.EndAngles

open Grid Prune Cells Strip.Core TreeCount Corners Incidence RowLedger
  VerticalEnds AngleLower ColourRun

variable {n y : Nat} {w : List (Pins n)} {T P F : List (Cell n)}

private theorem sumErase {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat)
    {x : α} {s : List α} (mem : x ∈ s) :
    f x + ((s.erase x).map f).sum = (s.map f).sum := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases h : a = x
    · subst a
      simp
    · have rest := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      simp [h]
      omega

/-- Sum over a prescribed set of columns in a single row. -/
private theorem rowBound (f : Cell n → Nat) (cols : List (Fin n)) (nd : cols.Nodup)
    (tree : T.Nodup) (hit : ∀ i ∈ cols, (y,i) ∈ T) :
    (cols.map (fun i => f (y,i))).sum ≤ (T.map f).sum := by
  induction cols generalizing T with
  | nil => simp
  | cons i cols ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have here := hit i (List.mem_cons.mpr (.inl rfl))
    obtain ⟨rest,_,keep⟩ := erase_info tree here
    have ok : ∀ j ∈ cols, (y,j) ∈ T.erase (y,i) := by
      intro j hj
      refine (keep _).mpr ⟨hit j (List.mem_cons.mpr (.inr hj)),?_⟩
      intro eq
      have same : j = i := congrArg Prod.snd eq
      exact fresh (same ▸ hj)
    rw [List.map_cons,List.sum_cons,← sumErase f here]
    exact Nat.add_le_add (Nat.le_refl _) (ih unique rest ok)

private theorem edge (nd : T.Nodup) {i : Fin n} (here : (y,i) ∈ T)
    (pos : 0 < degV T (y,i)) : ∃ r : Nat, (r,i) ∈ T ∧ (r+1,i) ∈ T := by
  by_cases below : X T (y+1) (i.val+1) = 1
  · exact ⟨y,here,(present nd (y+1) i).mp below⟩
  have a := bit nd (y+1) (i.val+1)
  have b := bit nd (y-1) (i.val+1)
  dsimp only [degV] at pos
  split at pos
  · omega
  · refine ⟨y-1,(present nd (y-1) i).mp (by omega),?_⟩
    rwa [show y-1+1 = y by omega]

private theorem rowUnits (y : Nat) (T : List (Cell n)) (cols : List (Fin n)) :
    2*cols.length ≤
      2*(cols.filter (fun i => decide (0 < degV T (y,i)))).length +
      (cols.map (fun i => degH T (y,i))).sum +
      (cols.map (fun i => surplus T (y,i))).sum := by
  induction cols with
  | nil => simp
  | cons i cols ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      List.filter_cons]
    by_cases h : 0 < degV T (y,i)
    · rw [if_pos (decide_eq_true h),List.length_cons]
      omega
    · rw [if_neg (by simpa using h)]
      have eq : surplus T (y,i) = 2 - degH T (y,i) :=
        if_pos (show degV T (y,i) = 0 by omega)
      omega

/-- For any row and any set of occupied columns, the deficit in the
angle count is bounded by their horizontal degrees. -/
theorem columns (L : Layout w T P F) (cols : List (Fin n)) (nd : cols.Nodup)
    (hit : ∀ i ∈ cols, (y,i) ∈ T) :
    2*cols.length ≤ (P.map (fun z => (Angles.bends T z).length)).sum +
      2 + (cols.map (fun i => degH T (y,i))).sum := by
  let active := cols.filter (fun i => decide (0 < degV T (y,i)))
  have existsEdge (i : Fin n) (hi : i ∈ active) : ∃ r, (r,i) ∈ T ∧ (r+1,i) ∈ T := by
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hi
    exact edge L.core.nd (hit i mem) (of_decide_eq_true yes)
  have a := AngleLower.columns L active (filtered _ _ nd) existsEdge
  have b := rowBound (surplus T) cols nd L.core.nd hit
  have c := rowUnits y T cols
  unfold active at a
  omega

section Width18

variable {w : List (Pins 18)} {T P F : List (Cell 18)}

theorem horizontal (L : Layout w T P F) (hit : ∀ i : Fin 6, (y,(triple 6 i).c) ∈ T) :
    10 ≤ (P.map (fun z => (Angles.bends T z).length)).sum +
      ((List.finRange 6).map (fun i => degH T (y,(triple 6 i).c))).sum := by
  let cols := (List.finRange 6).map (fun i => (triple 6 i).c)
  have nd : cols.Nodup := by decide +kernel
  have all (j : Fin 18) (mem : j ∈ cols) : (y,j) ∈ T := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact hit i
  have h := columns L cols nd all
  simp only [cols,List.length_map,List.length_finRange,List.map_map,Function.comp_def] at h
  omega

/-- The six centre sites and the remaining tree sites in the same row
pay jointly with the angles. No assumption on the height is required. -/
theorem bound (L : Layout w T P F) (hit : ∀ i : Fin 6, (y,(triple 6 i).c) ∈ T) :
    16 ≤ (P.map (fun z => (Angles.bends T z).length)).sum +
      (T.filter (fun z => z.1 == y)).length := by
  have h := horizontal L hit
  have e := EndExtra.exactRow L.core.nd hit
  omega

/-- Two further free sites on the rim raise the cost to at least 18. -/
theorem cost (L : Layout w T P F) (hit : ∀ i : Fin 6, (y,(triple 6 i).c) ∈ T)
    (more : (T.filter (fun z => z.1 == y)).length + 2 ≤ (F.filter (rim w)).length) :
    18 ≤ total w T := by
  have h := bound L hit
  have b := Incidence.boundary L
  rw [Angles.sum L.core (fun q h => (L.marks q).mp h)] at b
  rw [RowLedger.sum_eq L]
  omega

end Width18

end Strip.EndAngles
