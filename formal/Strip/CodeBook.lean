import Strip.Grid

/-!
# Counting disjoint alternatives on a bounded support

A member of the support has three possible statuses, left only, right
only or neither. Outside the support it must have the third status.
The support list need not be duplicate free. The indexed enumeration
counts words over an arbitrary finite alphabet, including duplicate
entries in the covering list.
-/

namespace Strip.CodeBook

open Grid

variable {α β : Type}

/-- A complete enumeration of pairs, counting duplicate entries as well. -/
theorem product (xs : List α) (ys : List β) :
    ∃ zs : List (α × β), zs.length = xs.length * ys.length ∧
      ∀ x ∈ xs, ∀ y ∈ ys, (x, y) ∈ zs := by
  refine ⟨xs.flatMap fun x => ys.map fun y => (x,y), ?_, ?_⟩
  · induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons, List.length_append,
        List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  · intro x hx y hy
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- List every assignment of values on xs. Positions outside xs keep d.
Repeated inputs can only increase this upper bound. -/
private theorem assignments (xs : List α) (ys : List β) (d : β) :
    ∃ zs : List (α → β), zs.length = ys.length ^ xs.length ∧
      ∀ f : α → β, (∀ x, f x ∈ ys) →
        ∃ g ∈ zs, (∀ x ∈ xs, g x = f x) ∧ (∀ x, x ∉ xs → g x = d) := by
  classical
  induction xs with
  | nil =>
    refine ⟨[fun _ => d], by simp, ?_⟩
    intro f _
    exact ⟨fun _ => d, by simp, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨fs, len, cover⟩ := ih
    obtain ⟨ps, count, pairs⟩ := product fs ys
    let extend := fun (p : (α → β) × β) z => if z = x then p.2 else p.1 z
    refine ⟨ps.map extend, ?_, ?_⟩
    · rw [List.length_map, count, len, List.length_cons, Nat.pow_succ]
    · intro f hf
      obtain ⟨g, hg, inside, outside⟩ := cover f hf
      refine ⟨extend (g, f x), List.mem_map.mpr ⟨_, pairs g hg _ (hf x), rfl⟩, ?_, ?_⟩
      · intro z hz
        by_cases eq : z = x
        · simp [extend, eq]
        · exact (if_neg eq).trans (inside z ((List.mem_cons.mp hz).resolve_left eq))
      · intro z hz
        have ne : z ≠ x := fun eq => hz (List.mem_cons.mpr (.inl eq))
        exact (if_neg ne).trans (outside z (fun h => hz (List.mem_cons.mpr (.inr h))))

private theorem rangeMem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange, List.mem_ofFn]

/-- Two disjoint predicates on at most N allowed points need only one
ternary symbol per point. Neither predicate is required to be nonempty. -/
theorem pairs (xs : List α) (N : Nat) (small : xs.length ≤ N) :
    ∃ ys : List ((α → Prop) × (α → Prop)), ys.length ≤ 3^N ∧
      ∀ a b, (∀ z, a z → b z → False) → (∀ z, a z → z ∈ xs) →
        (∀ z, b z → z ∈ xs) → (a,b) ∈ ys := by
  classical
  obtain ⟨fs, len, cover⟩ := assignments xs (List.finRange 3) 0
  let read := fun (f : α → Fin 3) => ((fun z => f z = 1), (fun z => f z = 2))
  refine ⟨fs.map read, ?_, ?_⟩
  · rw [List.length_map, len, List.length_finRange]
    exact Nat.pow_le_pow_right (by decide) small
  · intro a b disjoint left right
    let f : α → Fin 3 := fun z => if a z then 1 else if b z then 2 else 0
    obtain ⟨g, hg, inside, outside⟩ := cover f (by simp [rangeMem])
    have same : g = f := by
      funext z
      by_cases h : z ∈ xs
      · exact inside z h
      · rw [outside z h]
        simp [f, mt (left z) h, mt (right z) h]
    refine List.mem_map.mpr ⟨g, hg, ?_⟩
    rw [same]
    apply Prod.ext
    · funext z
      by_cases ha : a z <;> by_cases hb : b z <;> simp [read, f, ha, hb]
    · funext z
      by_cases ha : a z
      · simp [read, f, ha]
        exact disjoint z ha
      · by_cases hb : b z <;> simp [read, f, ha, hb]

/-- A list of m symbols gives at most m^n words indexed by n columns. -/
theorem indexed (n : Nat) (ys : List β) (d : β) (all : ∀ y, y ∈ ys) :
    ∃ xs : List (Fin n → β), xs.length = ys.length ^ n ∧ ∀ f, f ∈ xs := by
  obtain ⟨fs, len, cover⟩ := assignments (List.finRange n) ys d
  rw [List.length_finRange] at len
  refine ⟨fs, len, ?_⟩
  intro f
  obtain ⟨g, hg, eq, _⟩ := cover f (fun x => all (f x))
  have h : g = f := funext fun i => eq i (by simp [rangeMem])
  exact h ▸ hg

end Strip.CodeBook
