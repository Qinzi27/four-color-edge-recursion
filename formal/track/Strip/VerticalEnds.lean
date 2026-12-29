import Strip.ColourRun
import Strip.RowLedger

/-!
# Vertical endpoints forced by six centre columns

In each column that contains a vertical tree edge, take the first edge's
upper endpoint and the last edge's lower endpoint. These are different
even when the two chosen edges coincide. No connectivity or acyclicity
is needed, and the column may contain multiple separated intervals.
-/
namespace Strip.VerticalEnds

open Grid Prune Cells Strip.Core TreeCount Corners Incidence RowLedger

set_option maxHeartbeats 1200000

variable {n : Nat} {T : List (Cell n)}

/-- Count vertical neighbours using the zero-based rows and the
one-based column convention of RowLedger.X. -/
def degV (T : List (Cell n)) (x : Cell n) : Nat :=
  (if x.1 = 0 then 0 else X T (x.1-1) (x.2.val+1)) + X T (x.1+1) (x.2.val+1)

private theorem countCons {α : Type} (test : α → Bool) (a : α) (xs : List α) :
    ((a :: xs).filter test).length = (if test a then 1 else 0) + (xs.filter test).length := by
  cases e : test a <;> simp [e, Nat.add_comm]

/-- This is exactly the number of touching cells of T in the same column. -/
theorem degV_eq_filter (T : List (Cell n)) (x : Cell n) :
    degV T x = (T.filter fun p => adjacent x p && decide (x.2 = p.2)).length := by
  induction T with
  | nil => simp [degV,X]
  | cons p T ih =>
    have step :
        (if adjacent x p && decide (x.2 = p.2) then 1 else 0) =
          (if x.1 = 0 then 0 else
            if p.1 = x.1-1 ∧ p.2.val+1 = x.2.val+1 then 1 else 0) +
          (if p.1 = x.1+1 ∧ p.2.val+1 = x.2.val+1 then 1 else 0) := by
      simp only [Bool.and_eq_true,decide_eq_true_eq,adjacent_iff,Touch,Forward]
      repeat' first | omega | split
    simp only [degV,X,countCons,Bool.and_eq_true,decide_eq_true_eq] at ih step ⊢
    by_cases top : x.1 = 0 <;> simp [top] at step ih ⊢ <;> omega

/-- Find both extremal rows of a nonempty predicate on a finite list.
The seed is itself a witness and may occur anywhere in the list. -/
private theorem extrema (test : Nat → Prop) (seed : Nat) (init : test seed)
    (xs : List (Cell n)) :
    ∃ a b : Nat, test a ∧ test b ∧ a ≤ b ∧
      ∀ p ∈ xs, test p.1 → a ≤ p.1 ∧ p.1 ≤ b := by
  classical
  induction xs with
  | nil => exact ⟨seed,seed,init,init,Nat.le_refl _,by simp⟩
  | cons q xs ih =>
    obtain ⟨a,b,ha,hb,le,bound⟩ := ih
    by_cases hit : test q.1
    · have left : test (min q.1 a) := by rw [Nat.min_def]; split <;> assumption
      have right : test (max q.1 b) := by rw [Nat.max_def]; split <;> assumption
      refine ⟨_,_,left,right,by omega,?_⟩
      intro p mem hp
      rcases List.mem_cons.mp mem with rfl | later
      · omega
      · have := bound p later hp
        omega
    · refine ⟨a,b,ha,hb,le,?_⟩
      intro p mem hp
      rcases List.mem_cons.mp mem with rfl | later
      · exact False.elim (hit hp)
      · exact bound p later hp

private def ends (T : List (Cell n)) :=
  T.filter (fun x => decide (degV T x = 1))

/-- The first and last vertical edges yield distinct endpoints in column i. -/
private theorem two (nd : T.Nodup) (i : Fin n)
    (edge : ∃ y : Nat, (y,i) ∈ T ∧ (y+1,i) ∈ T) :
    ∃ a b : Nat, a < b ∧ (a,i) ∈ ends T ∧ (b,i) ∈ ends T := by
  obtain ⟨y,hy⟩ := edge
  obtain ⟨a,b,⟨ha,ha'⟩,⟨hb,hb'⟩,le,bound⟩ :=
    extrema (fun r => (r,i) ∈ T ∧ (r+1,i) ∈ T) y hy T
  have above : a ≠ 0 → X T (a-1) (i.val+1) = 0 := by
    intro pos
    have small := bit nd (a-1) (i.val+1)
    by_cases h : X T (a-1) (i.val+1) = 1
    · have prev := (present nd (a-1) i).mp h
      have low : a ≤ a-1 :=
        (bound (a-1,i) prev ⟨prev,by change (a-1+1,i) ∈ T; rwa [Nat.sub_add_cancel (by omega)]⟩).1
      omega
    · omega
  have below : X T (b+1+1) (i.val+1) = 0 := by
    have small := bit nd (b+1+1) (i.val+1)
    by_cases h : X T (b+1+1) (i.val+1) = 1
    · have later := (present nd (b+1+1) i).mp h
      have high : b+1 ≤ b := (bound (b+1,i) hb' ⟨hb',later⟩).2
      omega
    · omega
  refine ⟨a,b+1,by omega,List.mem_filter.mpr ⟨ha,?_⟩,List.mem_filter.mpr ⟨hb',?_⟩⟩
  · apply decide_eq_true
    simp only [degV,(present nd (a+1) i).mpr ha']
    split
    · rfl
    · rename_i h
      rw [above h]
  · apply decide_eq_true
    simp [degV,below,(present nd b i).mpr hb]

/-- Witness list, keeping the columns of its members for the induction. -/
private theorem witnesses (nd : T.Nodup) (cols : List (Fin n)) (unique : cols.Nodup)
    (edge : ∀ i ∈ cols, ∃ y : Nat, (y,i) ∈ T ∧ (y+1,i) ∈ T) :
    ∃ s : List (Cell n), s.Nodup ∧ s.length = 2*cols.length ∧
      ∀ x ∈ s, x ∈ ends T ∧ x.2 ∈ cols := by
  induction cols with
  | nil => exact ⟨[],by simp⟩
  | cons i cols ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    obtain ⟨a,b,lt,ha,hb⟩ := two nd i (edge i (by simp))
    obtain ⟨s,ns,len,sub⟩ := ih tail (fun j h => edge j (List.mem_cons.mpr (.inr h)))
    have miss (r : Nat) : (r,i) ∉ s := fun mem => fresh (sub _ mem).2
    refine ⟨(a,i)::(b,i)::s,?_,?_,?_⟩
    · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨miss b,ns⟩⟩
      intro h
      rcases List.mem_cons.mp h with eq | mem
      · have : a = b := congrArg Prod.fst eq
        omega
      · exact miss a mem
    · simp only [List.length_cons]
      omega
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | rem
      · exact ⟨ha,List.mem_cons.mpr (.inl rfl)⟩
      rcases List.mem_cons.mp rem with rfl | last
      · exact ⟨hb,List.mem_cons.mpr (.inl rfl)⟩
      · exact ⟨(sub x last).1,List.mem_cons.mpr (.inr (sub x last).2)⟩

/-- Two vertical endpoints per occupied column, valid at arbitrary width. -/
theorem countColumns (nd : T.Nodup) (cols : List (Fin n)) (unique : cols.Nodup)
    (edge : ∀ i ∈ cols, ∃ y : Nat, (y,i) ∈ T ∧ (y+1,i) ∈ T) :
    2*cols.length ≤ (T.filter (fun x => decide (degV T x = 1))).length := by
  obtain ⟨s,ns,len,sub⟩ := witnesses nd cols unique edge
  rw [←len]
  exact Degree.card_le ns (fun x h => (sub x h).1)

/-- The six centre columns in a pair of consecutive standard rows. -/
theorem count {T : List (Cell 18)} (nd : T.Nodup)
    (hit : ∃ y : Nat, ∀ i : Fin 6, (y,(ColourRun.triple 6 i).c) ∈ T ∧
      (y+1,(ColourRun.triple 6 i).c) ∈ T) :
    12 ≤ (T.filter (fun x => decide (degV T x = 1))).length := by
  let cols := (List.finRange 6).map (fun i => (ColourRun.triple 6 i).c)
  have unique : cols.Nodup := by decide +kernel
  have len : 2*cols.length = 12 := by decide +kernel
  obtain ⟨y,h⟩ := hit
  rw [←len]
  apply countColumns nd cols unique
  intro j mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨y,h i⟩

end Strip.VerticalEnds
