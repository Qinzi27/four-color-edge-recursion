import Strip.Grid

/-!
# Counting possible frontier rows through dense prescriptions

Read a row from left to right, using the frame as the initial colour.
A free position can take each of the three colours different from its
predecessor. A pin needs only one candidate, even if it later fails an
adjacency test. We may retain extra candidates, since the argument only
needs a cover. It never assumes a colouring satisfying just these checks
extends to a whole rectangle.
-/
namespace Strip.StateSize

open Grid

variable {α β γ : Type} {n : Nat}

/-- Horizontal adjacency starting with a specified predecessor. -/
private def follows (a : Fin 4) (z : Full n) : Prop :=
  (∀ i, i.val = 0 → z i ≠ a) ∧ ∀ i k, i.val + 1 = k.val → z i ≠ z k

/-- A necessary horizontal check, including the left frame only. -/
def legal (z : Full n) : Prop := follows 1 z

/-- The frontier row agrees with all prescribed cells. -/
def Matches (p : Pins n) (z : Full n) : Prop := ∀ i c, p i = some c → z i = c

/-- Each choice is a function of the preceding cell, so the same list
works for every possible predecessor. At free cells the three nonzero
increments modulo four give precisely the other colours. -/
private theorem first (u : Option (Fin 4)) :
    ∃ fs : List (Fin 4 → Fin 4), fs.length = (if u.isSome then 1 else 3) ∧
      ∀ a x : Fin 4, x ≠ a → (∀ c, u = some c → x = c) → ∃ f ∈ fs, f a = x := by
  cases u with
  | some c =>
    exact ⟨[fun _ => c], rfl, fun _ _ _ h => ⟨fun _ => c, by simp, (h c rfl).symm⟩⟩
  | none =>
    refine ⟨[fun a => a+1, fun a => a+2, fun a => a+3], rfl, ?_⟩
    intro a x h _
    have increments : ∀ b y : Fin 4, y ≠ b → b+1 = y ∨ b+2 = y ∨ b+3 = y := by decide
    rcases increments a x h with e | e | e
    · exact ⟨fun a => a+1, by simp, e⟩
    · exact ⟨fun a => a+2, by simp, e⟩
    · exact ⟨fun a => a+3, by simp, e⟩

/-- Splitting off the first cell accounts for exactly its pin indicator. -/
theorem splitCount (p : Pins (n+1)) :
    pinCount p = pinCount (fun i : Fin n => p i.succ) + (if (p 0).isSome then 1 else 0) := by
  unfold pinCount
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  split <;> simp [Function.comp_def]

/-- A product of two lists has its expected length even with duplicates. -/
private theorem productLength (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Apply the first choice, passing the resulting colour to the suffix. -/
private def prepend (f : Fin 4 → Fin 4) (g : Fin 4 → Full n) (a : Fin 4) : Full (n+1) :=
  Fin.cases (motive := fun _ => Fin 4) (f a) (g (f a))

/-- Count one factor of three for each free cell, uniformly in the
predecessor and independently of constraints imposed by future rows. -/
private theorem codes (p : Pins n) :
    ∃ fs : List (Fin 4 → Full n), fs.length = 3 ^ (n - pinCount p) ∧
      ∀ a z, follows a z → Matches p z → ∃ g ∈ fs, g a = z := by
  induction n with
  | zero =>
    let empty := fun (_ : Fin 4) (i : Fin 0) => Fin.elim0 (α := Fin 4) i
    exact ⟨[empty], by simp, fun _ _ _ _ => ⟨empty, by simp, funext fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    let q : Pins n := fun i => p i.succ
    obtain ⟨fs, size, head⟩ := first (p 0)
    obtain ⟨gs, count, tail⟩ := ih q
    refine ⟨fs.flatMap (fun f => gs.map (prepend f)), ?_, ?_⟩
    · rw [productLength, size, count, splitCount]
      have bound := pinCount_le q
      change _ = 3 ^ (n+1 - (pinCount q + (if (p 0).isSome then 1 else 0)))
      split
      · rw [Nat.one_mul, Nat.succ_sub_succ_eq_sub]
      · rw [show n+1 - (pinCount q + 0) = n - pinCount q + 1 by omega,
            Nat.pow_succ, Nat.mul_comm]
    intro a z hz hp
    let t : Full n := fun i => z i.succ
    have ht : follows (z 0) t := by
      constructor
      · intro i hi
        exact Ne.symm (hz.2 0 i.succ (by simp [hi]))
      · intro i k h
        exact hz.2 i.succ k.succ (by simp [h])
    obtain ⟨f, hf, front⟩ := head a (z 0) (hz.1 0 rfl) (hp 0)
    obtain ⟨g, hg, rest⟩ := tail (z 0) t ht (fun i => hp i.succ)
    refine ⟨prepend f g, List.mem_flatMap.mpr
      ⟨f, hf, List.mem_map.mpr ⟨g, hg, rfl⟩⟩, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [prepend] using front
    · simp [prepend, front, rest, t]

/-- The cover count is valid at any width, including after releasing one pin. -/
theorem rowCount (p : Pins n) :
    ∃ xs : List (Full n), xs.length = 3^(n - pinCount p) ∧
      ∀ z, legal z → Matches p z → z ∈ xs := by
  obtain ⟨fs, count, hit⟩ := codes p
  refine ⟨fs.map (fun f => f 1), by rw [List.length_map, count], ?_⟩
  intro z hz hp
  exact List.mem_map.mpr (hit 1 z hz hp)

/-- A width-eighteen row with at least twelve pins has at most six free
positions. Setting the initial predecessor to the frame gives a list of
length at most 3^6 = 729 covering every possible frontier colouring. -/
theorem rows (p : Pins 18) (many : 12 ≤ pinCount p) :
    ∃ xs : List (Full 18), xs.length ≤ 729 ∧ ∀ z, legal z → Matches p z → z ∈ xs := by
  obtain ⟨xs, count, hit⟩ := rowCount p
  refine ⟨xs, ?_, hit⟩
  rw [count]
  exact Nat.pow_le_pow_right (n := 3) (j := 6) (by decide) (by omega)

end Strip.StateSize
