import Strip.AngleLower

/-!
# Horizontal neighbours of the six centre sites

The triples partition the row. Each tree site in a triple contributes
either its central term or one horizontal neighbour of that centre.
The identity counts multiplicities even when a list contains repeats.
-/
namespace Strip.EndExtra

open Grid Prune ColourRun RowLedger AngleLower

set_option maxHeartbeats 1000000

private theorem sumSplit {α : Type} (xs : List α) (f a b : α → Nat)
    (eq : ∀ i, f i = a i + b i) :
    (xs.map f).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,eq x]
    omega

private def share (T : List (Cell 18)) (y : Nat) (i : Fin 6) : Nat :=
  X T y ((triple 6 i).c.val+1) + degH T (y,(triple 6 i).c)

/-- Contribution of one cell in the specified row. RowLedger.X is
one-based on the column coordinate, unlike the Fin 18 cell itself. -/
private def part (j : Fin 18) (i : Fin 6) : Nat :=
  (if j.val+1 = (triple 6 i).c.val+1 then 1 else 0) +
  (if j.val+1 = (triple 6 i).c.val then 1 else 0) +
  (if j.val+1 = (triple 6 i).c.val+2 then 1 else 0)

private theorem unique : ∀ j : Fin 18, ((List.finRange 6).map (part j)).sum = 1 := by
  decide +kernel

private theorem countCons {α : Type} (test : α → Bool) (x : α) (xs : List α) :
    ((x :: xs).filter test).length = (if test x then 1 else 0) + (xs.filter test).length := by
  cases e : test x <;> simp [e,Nat.add_comm]

private theorem partition (T : List (Cell 18)) (y : Nat) :
    ((List.finRange 6).map (share T y)).sum =
      (T.filter (fun z => z.1 == y)).length := by
  induction T with
  | nil => rfl
  | cons z T ih =>
    obtain ⟨r,j⟩ := z
    rw [countCons]
    by_cases on : r = y
    · subst r
      have step (i : Fin 6) :
          share ((y,j)::T) y i = part j i + share T y i := by
        simp only [share,part,degH,X,countCons,decide_eq_true_eq,true_and]
        omega
      rw [sumSplit _ _ _ _ step,unique,ih]
      simp
    · have step : share ((r,j)::T) y = share T y := by
        funext i
        simp [share,degH,X,on]
      rw [step,ih]
      simp [on]

/-- When the six centres are present, all remaining sites in the row
are accounted for exactly once by horizontal incidences. -/
theorem exactRow {T : List (Cell 18)} {y : Nat} (nd : T.Nodup)
    (hit : ∀ i : Fin 6, (y,(triple 6 i).c) ∈ T) :
    6 + ((List.finRange 6).map (fun i => degH T (y,(triple 6 i).c))).sum =
      (T.filter (fun z => z.1 == y)).length := by
  have eq (i : Fin 6) : share T y i = 1 + degH T (y,(triple 6 i).c) := by
    rw [share,(present nd y _).mpr (hit i)]
  rw [←partition,sumSplit _ _ (fun _ => 1) _ eq]
  rfl

theorem bound {T : List (Cell 18)} {y : Nat} (nd : T.Nodup)
    (hit : ∀ i : Fin 6, (y,(triple 6 i).c) ∈ T) :
    6 + ((List.finRange 6).map (fun i => degH T (y,(triple 6 i).c))).sum ≤
      (T.filter (fun z => z.1 == y)).length :=
  Nat.le_of_eq (exactRow nd hit)

end Strip.EndExtra
