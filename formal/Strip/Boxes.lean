import Std

/-!
# Choosing a fixed total length from many short blocks

For S > 0 we use L = 2·S!. Each d in the interval 1…S divides L.
Among at least S·L blocks there must be L blocks with a common
length d. Selecting exactly L/d of them gives a sublist with sum L.
All selections preserve the order in the original list.
-/

namespace Strip.Boxes

/-- A common even multiple. This deliberately avoids a least-common-multiple
calculation, since the pumping argument only needs one valid shift. -/
def period : Nat → Nat
  | 0 => 2
  | s + 1 => period s * (s + 1)

theorem period_pos (S : Nat) : 0 < period S := by
  induction S with
  | zero => decide
  | succ s ih => exact Nat.mul_pos ih (Nat.succ_pos s)

theorem period_even (S : Nat) : period S % 2 = 0 := by
  induction S with
  | zero => decide
  | succ s ih =>
    change (period s * (s + 1)) % 2 = 0
    rw [Nat.mul_mod, ih]
    simp

theorem period_dvd (S d : Nat) (hp : 0 < d) (hs : d ≤ S) :
    d ∣ period S := by
  induction S with
  | zero => omega
  | succ s ih =>
    change d ∣ period s * (s + 1)
    by_cases hd : d = s + 1
    · exact ⟨period s, by rw [hd, Nat.mul_comm]⟩
    · obtain ⟨q, hq⟩ := ih (by omega)
      exact ⟨q * (s + 1), by rw [hq, Nat.mul_assoc]⟩

/-- Every position belongs to exactly one half of a Boolean partition. -/
private theorem split_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter, hx] <;> omega

/-- Discarding blocks cannot increase the number satisfying a second test. -/
private theorem filter_le {α : Type} (keep test : α → Bool) (xs : List α) :
    ((xs.filter keep).filter test).length ≤ (xs.filter test).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases hx : keep x <;> cases ht : test x <;>
      simp [List.filter, hx, ht] at ih ⊢ <;> omega

/-- A nonempty list of lengths in 1…s forces s to be positive. -/
private theorem nonempty_bound {α : Type} (f : α → Nat) (s : Nat) (xs : List α)
    (h : ∀ x ∈ xs, 1 ≤ f x ∧ f x ≤ s) (hl : 0 < xs.length) : 0 < s := by
  cases xs with
  | nil => simp at hl
  | cons x xs =>
    have hx := h x (by simp)
    omega

/-- Counting by the value of f, without identifying equal positions.
If the final box has fewer than K positions, strictly more than s·K
positions remain in the first s boxes. -/
theorem abundant {α : Type} (f : α → Nat) (S K : Nat) (xs : List α)
    (h : ∀ x ∈ xs, 1 ≤ f x ∧ f x ≤ S) (hl : S * K ≤ xs.length) (hs : 0 < S) :
    ∃ d, 1 ≤ d ∧ d ≤ S ∧ K ≤ (xs.filter (fun x => f x == d)).length := by
  induction S generalizing xs with
  | zero => omega
  | succ s ih =>
    let p := fun x => f x == s + 1
    let ys := xs.filter (fun x => !(p x))
    by_cases enough : K ≤ (xs.filter p).length
    · exact ⟨s + 1, by omega, by omega, enough⟩
    · have sizes : (xs.filter p).length + ys.length = xs.length :=
        split_length p xs
      have more : s * K < ys.length := by
        rw [Nat.succ_mul] at hl
        omega
      have bound : ∀ x ∈ ys, 1 ≤ f x ∧ f x ≤ s := by
        intro x hx
        have mem := List.mem_filter.mp hx
        have prev := h x mem.1
        have miss : f x ≠ s + 1 := by
          intro eq
          have bad : (!(f x == s + 1)) = true := mem.2
          simp [eq] at bad
        omega
      have pos := nonempty_bound f s ys bound (by omega)
      obtain ⟨d, hd, le, many⟩ := ih ys bound (Nat.le_of_lt more) pos
      refine ⟨d, hd, by omega, ?_⟩
      exact Nat.le_trans many (filter_le (fun x => !(p x)) (fun x => f x == d) xs)

/-- Select q occurrences of d, skipping every other position.
The constructors of Sublist record whether the first block is omitted
or retained, including when two adjacent blocks have equal lengths. -/
private theorem select_eq (d : Nat) (xs : List Nat) (q : Nat)
    (many : q ≤ (xs.filter (fun x => x == d)).length) :
    ∃ ys : List Nat, ys.Sublist xs ∧ ys.sum = d * q := by
  induction xs generalizing q with
  | nil =>
    have hq : q = 0 := by simpa using many
    exact ⟨[], .slnil, by simp [hq]⟩
  | cons x xs ih =>
    by_cases eq : x = d
    · subst x
      cases q with
      | zero =>
        obtain ⟨ys, sub, total⟩ := ih 0 (Nat.zero_le _)
        exact ⟨ys, .cons _ sub, total⟩
      | succ q =>
        have rest : q ≤ (xs.filter (fun x => x == d)).length := by
          simpa [List.filter] using many
        obtain ⟨ys, sub, total⟩ := ih q rest
        exact ⟨d :: ys, .cons₂ _ sub, by
          rw [List.sum_cons, total, Nat.mul_succ, Nat.add_comm]⟩
    · have rest : q ≤ (xs.filter (fun x => x == d)).length := by
        have no : (x == d) = false := by simp [eq]
        simpa [List.filter, no] using many
      obtain ⟨ys, sub, total⟩ := ih q rest
      exact ⟨ys, .cons _ sub, total⟩

/-- The desired sublist consists of whole blocks and has total length L. -/
theorem choose (S : Nat) (xs : List Nat)
    (bound : ∀ x ∈ xs, 0 < x ∧ x ≤ S)
    (enough : S * period S ≤ xs.length) (hs : 0 < S) :
    ∃ ys : List Nat, ys.Sublist xs ∧ ys.sum = period S := by
  obtain ⟨d, hd, le, many⟩ :=
    abundant (fun x => x) S (period S) xs bound enough hs
  obtain ⟨q, hq⟩ := period_dvd S d hd le
  have small : q ≤ period S := by
    rw [hq]
    have h := Nat.mul_le_mul_right q hd
    simpa using h
  obtain ⟨ys, sub, total⟩ := select_eq d xs q (Nat.le_trans small many)
  exact ⟨ys, sub, total.trans hq.symm⟩

/-- Alternate notation for using the common span with a labelled block list. -/
abbrev span := period

theorem span_pos (S : Nat) : 0 < span S := period_pos S
theorem span_even (S : Nat) : span S % 2 = 0 := period_even S
theorem span_dvd (S d : Nat) (hp : 0 < d) (hs : d ≤ S) : d ∣ span S :=
  period_dvd S d hp hs

end Strip.Boxes
