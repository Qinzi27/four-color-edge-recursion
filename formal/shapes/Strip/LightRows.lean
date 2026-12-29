import Strip.FreeRows
import Strip.BandBudget

/-!
# One available unit in a band

A sharp charge bound of one forbids any horizontal run.  An omitted
bend at a pin strictly inside the band would exhibit such a run on
the preceding or following row.  Thus the original fees in the
interior coincide pointwise with, or lie below, the sharp fees.
-/

namespace Strip.LightRows

open Grid Prune Cells TreeCount CornerGrid Incidence RowLedger

variable {w : Board} {T P F : Sites} {a n y : Nat}

/-- The pair condition allows a unit on a single cell. -/
def Few (w : Board) (T : Sites) (a n : Nat) : Prop :=
  ∀ x : Cell 18, a ≤ x.1 → x.1 < a+n → ∀ z : Cell 18, a ≤ z.1 → z.1 < a+n →
    TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z) ≤ 1

theorem noEdge (L : Layout w T P F) (few : Few w T a n)
    (low : a ≤ y) (hi : y < a+n) {i j : Fin 18}
    (adj : i.val+1 = j.val) (first : (y,i) ∈ T) (second : (y,j) ∈ T) : False := by
  obtain ⟨p,q,neq,_,_,u,v⟩ := SixCuts.twoInRow L adj first second
  have limit := few (y,p) low hi (y,q) low hi
  rw [if_neg (by simp [Ne.symm neq])] at limit
  omega

theorem point (L : Layout w T P F) (few : Few w T a n)
    (low : a < y) (hi : y+1 < a+n) (c : Fin 18) :
    fee w T (y,c) ≤ TurnFee.sharp w T (y,c) := by
  by_cases t : (y,c) ∈ T
  · rw [fee,TurnFee.sharp,if_pos t,if_pos t]
    omega
  have no : (Angles.bends T (y,c)).length = 0 := by
    by_cases pos : 0 < (Angles.bends T (y,c)).length
    · obtain ⟨⟨r,j⟩,turn⟩ := List.length_pos_iff_exists_mem.mp pos
      obtain ⟨tr,near,horiz,_,b⟩ := Angles.mem_bends.mp turn
      dsimp only [Angles.colArm] at b
      dsimp only at near horiz
      rcases horiz with step | step
      · exact False.elim (noEdge L few (by omega) (by omega) step tr b)
      · exact False.elim (noEdge L few (by omega) (by omega) step b tr)
    · omega
  rw [fee,TurnFee.sharp,if_neg t,if_neg t,Angles.extra,no,Nat.sub_zero]
  exact Nat.le_refl _

private theorem sumOne (s : Sites) (nd : s.Nodup) (f : Cell 18 → Nat)
    (test : ∀ x ∈ s, ∀ z ∈ s, f x + (if z=x then 0 else f z) ≤ 1) :
    (s.map f).sum ≤ 1 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have top := test x (by simp)
    rw [List.map_cons,List.sum_cons]
    by_cases h : f x = 0
    · rw [h,Nat.zero_add]
      exact ih rest (fun p hp q hq => test _ (List.mem_cons.mpr (.inr hp))
        _ (List.mem_cons.mpr (.inr hq)))
    have one := top x (by simp)
    have zero : ∀ z ∈ s, f z = 0 := by
      intro z hz
      have ne : z ≠ x := fun eq => fresh (eq ▸ hz)
      have lim := top z (List.mem_cons.mpr (.inr hz))
      rw [if_neg ne] at lim
      omega
    have none : (s.map f).sum = 0 := by
      clear ih rest test top fresh one nd
      induction s with
      | nil => rfl
      | cons y s ih =>
        rw [List.map_cons,List.sum_cons,zero y (by simp),Nat.zero_add]
        exact ih (fun z hz => zero z (List.mem_cons.mpr (.inr hz)))
    simpa [none] using one

private def stripe (a : Nat) (rows : List Nat) : Sites :=
  rows.flatMap fun k => (List.finRange 18).map fun i => (a+k,i)

private theorem stripeRow (z : Cell 18) (rows : List Nat) (h : z ∈ stripe a rows) :
    ∃ k ∈ rows, z.1 = a+k := by
  obtain ⟨k,m,b⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
  exact ⟨k,m,rfl⟩

private theorem unique (a : Nat) (rows : List Nat) (nd : rows.Nodup) :
    (stripe a rows).Nodup := by
  induction rows with
  | nil => simp [stripe]
  | cons k rows ih =>
    obtain ⟨free,rest⟩ := List.nodup_cons.mp nd
    change ((List.finRange 18).map (fun i => (a+k,i)) ++ stripe a rows).Nodup
    refine List.nodup_append.mpr ⟨?_,ih rest,?_⟩
    · apply List.pairwise_map.mpr
      have h : (List.finRange 18).Nodup := by decide +kernel
      exact h.imp fun {c d} ne eq => ne (congrArg Prod.snd eq)
    · rintro x hx z hz rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,m,e⟩ := stripeRow _ rows hz
      dsimp only at e
      exact free ((show j=k by omega) ▸ m)

private theorem add (s t : List Nat) : (s ++ t).sum = s.sum + t.sum := by
  induction s with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

private theorem sumRows (w : Board) (T : Sites) (a : Nat) (rows : List Nat) :
    (rows.map (fun k => row w T (a+k))).sum = ((stripe a rows).map (fee w T)).sum := by
  induction rows with
  | nil => rfl
  | cons k rows ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change _ = (((List.finRange 18).map (fun i => (a+k,i)) ++ stripe a rows).map (fee w T)).sum
    rw [List.map_append,add,List.map_map]
    rfl

/-- The conclusion holds for an arbitrary length of interior interval. -/
theorem interior (L : Layout w T P F) (few : Few w T a (n+2)) :
    BandBudget.tally (RowLedger.row w T) (a+1) n ≤ 1 := by
  let s := stripe (a+1) (List.range n)
  have valid (x : Cell 18) (hx : x ∈ s) : a < x.1 ∧ x.1+1 < a+(n+2) := by
    obtain ⟨k,m,e⟩ := stripeRow _ _ hx
    have b := List.mem_range.mp m
    omega
  unfold BandBudget.tally
  rw [sumRows]
  apply sumOne s (unique _ _ List.nodup_range)
  rintro ⟨r,i⟩ hx ⟨y,j⟩ hz
  have x := valid _ hx
  have z := valid _ hz
  dsimp only at x z
  have p := point L few x.1 x.2 i
  have q := point L few z.1 z.2 j
  have both := few (r,i) (by dsimp; omega) (by dsimp; omega) (y,j) (by dsimp; omega)
    (by dsimp; omega)
  by_cases same : (y,j) = (r,i) <;> simp only [same,↓reduceIte] at both ⊢ <;> omega

/-- The thirteen-row application. The upper and lower margins are
part of the cap interface but are unnecessary for the local implication. -/
theorem cheap (L : Layout w T P F) (big : 23 ≤ w.length)
    (lo : 11 ≤ a) (hi : a+13+11 ≤ w.length)
    (few : ∀ x : Cell 18, a ≤ x.1 → x.1 < a+13 → ∀ z : Cell 18, a ≤ z.1 → z.1 < a+13 →
      TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z) ≤ 1) :
    BandBudget.tally (RowLedger.row w T) (a+1) 11 ≤ 1 := by
  have _margins : 23 ≤ w.length ∧ 11 ≤ a ∧ a+13+11 ≤ w.length := ⟨big,lo,hi⟩
  exact interior L few

end Strip.LightRows
