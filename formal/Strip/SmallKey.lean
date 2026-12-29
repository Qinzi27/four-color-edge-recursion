import Strip.StateSize
import Strip.CodeBook
import Strip.Exchange

/-!
# Counting the additional witnesses at a dense cut

With k pins, releasing one leaves at most 19-k free columns in width
eighteen. Each of the k witnesses needs at most 3^(19-k) choices.
At unoccupied positions we use the same fixed row in every key. Since
k ≥ 12, the exponent k(19-k) is at most 84, attained at k = 12.
-/
namespace Strip.SmallKey

open Grid Exchange StateSize

variable {α β : Type} {n : Nat}

private theorem listed (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange, List.mem_ofFn]

/-- Clearing one position loses at most one of the counted pins. -/
private theorem loss (p : Pins n) (i : Fin n) :
    pinCount p ≤ pinCount (clearAt p i) + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [splitCount, splitCount (clearAt p i)]
    refine Fin.cases ?_ (fun j => ?_) i
    · have t : (fun k : Fin n => clearAt p 0 k.succ) = (fun k => p k.succ) := by
        funext k
        simp [clearAt, Fin.succ_ne_zero k]
      rw [t]
      split <;> omega
    · have t : (fun k : Fin n => clearAt p j.succ k.succ) =
          clearAt (fun k => p k.succ) j := by
        funext k
        simp [clearAt]
      have z : clearAt p j.succ 0 = p 0 := by
        simp [clearAt, Ne.symm (Fin.succ_ne_zero j)]
      rw [t, z]
      have h := ih (fun k => p k.succ) j
      omega

/-- At each listed position use a cover that may depend on the position.
Outside the list all entries are fixed to d. -/
private theorem selections (is : List α) (d : β) (ok : α → β → Prop) (m : Nat)
    (choices : ∀ i, ∃ xs : List β, xs.length ≤ m ∧ ∀ z, ok i z → z ∈ xs) :
    ∃ fs : List (α → β), fs.length ≤ m ^ is.length ∧
      ∀ f : α → β, (∀ i ∈ is, ok i (f i)) →
        ∃ g ∈ fs, (∀ i ∈ is, g i = f i) ∧ (∀ i, i ∉ is → g i = d) := by
  classical
  induction is with
  | nil =>
    refine ⟨[fun _ => d], by simp, ?_⟩
    intro f _
    exact ⟨fun _ => d, by simp, by simp, by simp⟩
  | cons i is ih =>
    obtain ⟨fs, len, hit⟩ := ih
    obtain ⟨zs, size, allowed⟩ := choices i
    obtain ⟨ps, count, pairs⟩ := CodeBook.product fs zs
    let put := fun (p : (α → β) × β) x => if x = i then p.2 else p.1 x
    refine ⟨ps.map put, ?_, ?_⟩
    · rw [List.length_map, count, List.length_cons, Nat.pow_succ]
      exact Nat.mul_le_mul len size
    intro f hf
    obtain ⟨g, hg, same, other⟩ := hit f (fun x hx => hf x (List.mem_cons.mpr (.inr hx)))
    refine ⟨put (g, f i), List.mem_map.mpr
      ⟨_, pairs g hg _ (allowed _ (hf i (by simp))), rfl⟩, ?_, ?_⟩
    · intro x hx
      by_cases eq : x = i
      · simp [put, eq]
      · exact (if_neg eq).trans (same x ((List.mem_cons.mp hx).resolve_left eq))
    · intro x hx
      have ne : x ≠ i := fun eq => hx (List.mem_cons.mpr (.inl eq))
      exact (if_neg ne).trans (other x (fun h => hx (List.mem_cons.mpr (.inr h))))

/-- A dense prescription bounds all witness tuples at once. If it is
sparse there is no obligation to include a tuple for this prescription. -/
private theorem tuples (p : Pins 18) :
    ∃ fs : List (Fin 18 → Full 18), fs.length ≤ 2187^12 ∧
      ∀ f, 12 ≤ pinCount p → (∀ i, p i = none → f i = fun _ => 0) →
        (∀ i, p i ≠ none → fit (clearAt p i) (f i)) → f ∈ fs := by
  by_cases dense : 12 ≤ pinCount p
  · let is := (List.finRange 18).filter (fun i => (p i).isSome)
    have active (i : Fin 18) : i ∈ is ↔ p i ≠ none := by
      rw [List.mem_filter, and_iff_right (listed i)]
      cases p i <;> simp
    have choices (i : Fin 18) : ∃ xs : List (Full 18), xs.length ≤ 3^(19 - pinCount p) ∧
        ∀ z, fit (clearAt p i) z → z ∈ xs := by
      obtain ⟨xs, size, hit⟩ := rowCount (clearAt p i)
      refine ⟨xs, ?_, fun z hz => hit z hz.1 hz.2⟩
      rw [size]
      have near := loss p i
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨fs, len, hit⟩ := selections is (fun _ => 0) (fun i => fit (clearAt p i))
      (3^(19 - pinCount p)) choices
    refine ⟨fs, Nat.le_trans len ?_, ?_⟩
    · have count : is.length = pinCount p := rfl
      rw [count, ← Nat.pow_mul]
      have bound : ∀ i : Fin 19, 12 ≤ i.val → (19-i.val)*i.val ≤ 84 := by decide
      exact Nat.pow_le_pow_right (n := 3) (j := 84) (by decide)
        (bound ⟨pinCount p, Nat.lt_succ_of_le (pinCount_le p)⟩ dense)
    intro f _ absent valid
    obtain ⟨g, hg, same, other⟩ := hit f (fun i hi => valid i ((active i).mp hi))
    have eq : g = f := by
      funext i
      by_cases h : p i = none
      · exact (other i (fun hi => (active i).mp hi h)).trans (absent i h).symm
      · exact same i ((active i).mpr h)
    exact eq ▸ hg
  · exact ⟨[], Nat.zero_le _, fun _ h => False.elim (dense h)⟩

/-- Combine per-letter coverings. Different letters may have different
covering lists, all bounded by the same number. -/
private theorem combine (ps : List (Pins 18)) :
    ∃ ks : List (Key 18), ks.length ≤ ps.length * 2187^12 ∧
      ∀ p ∈ ps, ∀ f, 12 ≤ pinCount p → (∀ i, p i = none → f i = fun _ => 0) →
        (∀ i, p i ≠ none → fit (clearAt p i) (f i)) → (p,f) ∈ ks := by
  induction ps with
  | nil => exact ⟨[], Nat.zero_le _, by simp⟩
  | cons p ps ih =>
    obtain ⟨ks, len, hit⟩ := ih
    obtain ⟨fs, size, cover⟩ := tuples p
    refine ⟨ks ++ fs.map (fun f => (p,f)), ?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add len size
    intro q h f dense absent valid
    rcases List.mem_cons.mp h with rfl | mem
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨f, cover f dense absent valid, rfl⟩))
    · exact List.mem_append.mpr (.inl (hit q mem f dense absent valid))

/-- Each column of the prescription has five symbols. For any fixed
prescription the active releases use at most 2187^12 = 3^84 tuples. -/
theorem keys (j : Nat) :
    ∃ ks : List (Key 18), ks.length ≤ 5^18 * 2187^12 ∧
      ∀ (l r : Word 18) (c : Code 18), Mark j l r c → 12 ≤ pinCount c.1.1 →
        (∀ i, c.1.1 i = none → c.1.2 i = fun _ => 0) → c.1 ∈ ks := by
  let symbols : List (Option (Fin 4)) := none :: (List.finRange 4).map some
  have all : ∀ y, y ∈ symbols := by
    intro y
    cases y <;> simp [symbols, listed]
  obtain ⟨ps, plen, hp⟩ := CodeBook.indexed 18 symbols none all
  obtain ⟨ks, len, hit⟩ := combine ps
  rw [plen, show symbols.length = 5 by decide] at len
  refine ⟨ks, len, ?_⟩
  intro l r c marked dense absent
  apply hit c.1.1 (hp _) c.1.2 dense absent
  obtain ⟨u, _, cut⟩ := marked.seam
  exact fun i hi => fits (cut i hi).1

end Strip.SmallKey
