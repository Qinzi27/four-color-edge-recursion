import Strip.Prune

/-!
# A disjoint enumeration of all cells

Build the list of marked cells and the complementary list of unmarked
cells by adding one row at a time. The marked part of a row uses the
very filter from Grid.pinCount. No assumptions on the board dimensions
or on minimality are needed.
-/
namespace Strip.Cells

open Grid Prune

variable {n : Nat}

def Marked (w : List (Pins n)) (p : Cell n) : Prop :=
  ∃ c, Placed w p c

def Free (w : List (Pins n)) (p : Cell n) : Prop :=
  Here w p ∧ ¬ Marked w p

/-- A list whose distinct indices have distinct entries has no duplicates. -/
private theorem separate {α : Type} (xs : List α)
    (inj : ∀ (i k : Nat) (hi : i < xs.length) (hk : k < xs.length),
      xs[i] = xs[k] → i = k) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro mem
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
      have bad := inj 0 (i+1) (by simp) (by simpa using hi) (by simpa using eq.symm)
      omega
    · intro i k hi hk eq
      have same := inj (i+1) (k+1) (by simpa using hi) (by simpa using hk)
        (by simpa using eq)
      omega

/-- Each valid column occurs once, even when there are no valid columns. -/
private theorem columns (n : Nat) :
    (List.finRange n).Nodup ∧ (∀ i : Fin n, i ∈ List.finRange n) ∧
    (List.finRange n).length = n := by
  have len : (List.finRange n).length = n := by simp
  have atIndex (i : Nat) (hi : i < (List.finRange n).length) :
      ((List.finRange n)[i]).val = i := by simp
  refine ⟨separate _ ?_, ?_, len⟩
  · intro i k hi hk eq
    exact (atIndex i hi).symm.trans ((congrArg Fin.val eq).trans (atIndex k hk))
  · intro i
    have hi : i.val < (List.finRange n).length := by rw [len]; exact i.isLt
    exact List.mem_iff_getElem.mpr ⟨i.val, hi, Fin.ext (atIndex i.val hi)⟩

private theorem filtered {α : Type} (test : α → Bool) (xs : List α)
    (nd : xs.Nodup) : (xs.filter test).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have later := ih tail
    have missing : x ∉ xs.filter test := fun h => fresh (List.mem_filter.mp h).1
    cases e : test x with
    | false =>
      rw [List.filter_cons, if_neg (by simp [e])]
      exact later
    | true =>
      rw [List.filter_cons, if_pos e]
      exact List.nodup_cons.mpr ⟨missing, later⟩

private theorem partition_length {α : Type} (test : α → Bool) (xs : List α) :
    (xs.filter test).length + (xs.filter (fun i => !test i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : test x <;> simp [e] <;> omega

/-- An injective map followed by a disjoint tail preserves duplicate-freeness. -/
private theorem place {α β : Type} (f : α → β) (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (inj : ∀ i k, f i = f k → i = k)
    (apart : ∀ i, f i ∉ ys) : (xs.map f ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨?_, ih tail⟩
    intro mem
    rcases List.mem_append.mp mem with early | late
    · obtain ⟨i, hi, eq⟩ := List.mem_map.mp early
      exact fresh ((inj i x eq) ▸ hi)
    · exact apart x late

private def top (i : Fin n) : Cell n := (0,i)
private def down (p : Cell n) : Cell n := (p.1+1,p.2)

private def addRow (xs : List (Fin n)) (ps : List (Cell n)) : List (Cell n) :=
  xs.map top ++ ps.map down

private theorem disjoint_row {xs : List (Fin n)} {ps : List (Cell n)}
    (hx : xs.Nodup) (hp : ps.Nodup) : (addRow xs ps).Nodup := by
  have shifted : (ps.map down ++ []).Nodup := by
    refine place down ps [] hp (by simp) ?_ (by simp)
    rintro ⟨r,i⟩ ⟨s,k⟩ eq
    simpa [down] using eq
  rw [List.append_nil] at shifted
  refine place top xs (ps.map down) hx shifted ?_ ?_
  · intro i k eq
    exact congrArg Prod.snd eq
  · intro i mem
    obtain ⟨⟨r,k⟩, _, eq⟩ := List.mem_map.mp mem
    simp [down, top] at eq

private theorem top_mem (xs : List (Fin n)) (ps : List (Cell n)) (i : Fin n) :
    (0,i) ∈ addRow xs ps ↔ i ∈ xs := by
  constructor
  · intro mem
    rcases List.mem_append.mp mem with first | later
    · obtain ⟨k, hk, eq⟩ := List.mem_map.mp first
      have same : k = i := congrArg Prod.snd eq
      exact same ▸ hk
    · obtain ⟨⟨r,k⟩, _, eq⟩ := List.mem_map.mp later
      simp [down] at eq
  · intro mem
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, mem, rfl⟩))

private theorem down_mem (xs : List (Fin n)) (ps : List (Cell n)) (r : Nat) (i : Fin n) :
    (r+1,i) ∈ addRow xs ps ↔ (r,i) ∈ ps := by
  constructor
  · intro mem
    rcases List.mem_append.mp mem with first | later
    · obtain ⟨k, _, eq⟩ := List.mem_map.mp first
      simp [top] at eq
    · obtain ⟨⟨s,k⟩, hk, eq⟩ := List.mem_map.mp later
      have same : (s,k) = (r,i) := by simpa [down] using eq
      exact same ▸ hk
  · intro mem
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(r,i), mem, rfl⟩))

/-- The enumeration counts prescribed cells exactly as Grid.countWord,
and together its two parts contain precisely the area of the board. -/
theorem enumerate (w : List (Pins n)) :
    ∃ P F : List (Cell n), P.Nodup ∧ F.Nodup ∧
      (∀ p, p ∈ P ↔ Marked w p) ∧ (∀ p, p ∈ F ↔ Free w p) ∧
      P.length = countWord w ∧ P.length + F.length = w.length * n := by
  induction w with
  | nil => exact ⟨[], [], by simp, by simp, by simp [Marked, Placed],
      by simp [Free, Here], rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨P, F, np, nf, pins, free, weight, area⟩ := ih
    obtain ⟨nd, allCols, width⟩ := columns n
    let used := fun i => (a i).isSome
    let xs := (List.finRange n).filter used
    let ys := (List.finRange n).filter (fun i => !used i)
    have parts : xs.length + ys.length = n := (partition_length used _).trans width
    refine ⟨addRow xs P, addRow ys F,
      disjoint_row (filtered used _ nd) np,
      disjoint_row (filtered (fun i => !used i) _ nd) nf, ?_, ?_, ?_, ?_⟩
    · rintro ⟨r,i⟩
      cases r with
      | zero =>
        rw [top_mem]
        change i ∈ (List.finRange n).filter used ↔ _
        rw [List.mem_filter, and_iff_right (allCols i)]
        cases eq : a i <;> simp [used, Marked, Placed, eq]
      | succ r =>
        rw [down_mem, pins]
        simp [Marked, Placed]
    · rintro ⟨r,i⟩
      cases r with
      | zero =>
        rw [top_mem]
        change i ∈ (List.finRange n).filter (fun k => !used k) ↔ _
        rw [List.mem_filter, and_iff_right (allCols i)]
        cases eq : a i <;> simp [used, Free, Here, Marked, Placed, eq]
      | succ r =>
        rw [down_mem, free]
        simp [Free, Here, Marked, Placed]
    · have h : xs.length = pinCount a := rfl
      have step : countWord (a :: w) = pinCount a + countWord w := by simp [countWord]
      rw [step, addRow, List.length_append, List.length_map, List.length_map, h, weight]
    · rw [List.length_cons, Nat.succ_mul]
      simp only [addRow, List.length_append, List.length_map]
      omega

end Strip.Cells
