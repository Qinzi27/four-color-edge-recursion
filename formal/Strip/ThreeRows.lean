import Strip.Grid

/-!
# From finite three-row data to the actual maximum

A row of prescriptions is packed in base eight, first column in the
least significant digit. Zero denotes a blank. The remaining digits
1 to 4 become the Lean colours 0 to 3. Filled rows are packed in base
four directly in Lean colours. Every conclusion speaks about Grid.rect.
-/
namespace Strip.ThreeRows

open Grid

def colour (v : Nat) : Fin 4 := ⟨v%4, Nat.mod_lt _ (by decide)⟩

def pins {n : Nat} (v : Nat) : Pins n := fun i =>
  let digit := v / 8^i.val % 8
  if digit = 0 then none else some (colour (digit-1))

def full {n : Nat} (v : Nat) : Full n := fun i => colour (v / 4^i.val)

abbrev Picture := Nat × Nat × Nat

variable {n : Nat}

def erase (a : Pins n) (i : Fin n) : Pins n := fun k =>
  if k = i then none else a k

abbrev RowOK (x : Full n) (a : Pins n) (y : Full n) : Prop :=
  (∀ i, x i ≠ y i) ∧
  (∀ i k : Fin n, i.val+1 = k.val → y i ≠ y k) ∧
  (∀ i : Fin n, (i.val=0 ∨ i.val+1=n) → y i ≠ 1) ∧
  (∀ i, a i = none ∨ a i = some (y i))

abbrev Fits (a b c : Pins n) (p : Picture) : Prop :=
  RowOK (fun _ => 1) a (full p.1) ∧
  RowOK (full p.1) b (full p.2.1) ∧
  RowOK (full p.2.1) c (full p.2.2) ∧
  (∀ i : Fin n, full p.2.2 i ≠ 1)

abbrev Palette (a : Pins n) (palette : List (Fin 4)) : Prop :=
  ∀ i : Fin n, a i = none ∨ (a i).getD 0 ∈ palette

theorem edge {j : Nat} {x y : Full n} {a : Pins n} (ok : RowOK x a y) :
    (rect n j).edge x a y := by
  refine ⟨ok.1, ok.2.1, ok.2.2.1, ?_⟩
  intro i c h
  rcases ok.2.2.2 i with bad | eq
  · rw [h] at bad
    contradiction
  · exact Option.some.inj (eq.symm.trans h)

theorem fill {j : Nat} {a b c : Pins n} {p : Picture} (ok : Fits a b c p) :
    (rect n j).can [a,b,c] :=
  ⟨full p.2.2, ⟨fun _ => 1, fun _ => rfl,
    ⟨full p.1, edge ok.1, full p.2.1, edge ok.2.1, full p.2.2,
      edge ok.2.2.1, rfl⟩⟩, ok.2.2.2⟩

theorem in_palette {a : Pins n} {palette : List (Fin 4)}
    (ok : Palette a palette) {i : Fin n} {c : Fin 4} (pin : a i = some c) :
    c ∈ palette := by
  have row := ok i
  simpa [pin] using row

/-- Enumerate the row containing the released cell. The column is
universally quantified, including the two columns adjacent to the frame. -/
theorem witness {j p : Nat} (a b c : Pins n) (palette : List (Fin 4))
    (x y z : Fin n → Picture)
    (count : countWord [a,b,c] = p)
    (budget : palette.length ≤ j ∧ Palette a palette ∧ Palette b palette ∧ Palette c palette)
    (deny : ¬ (rect n j).can [a,b,c])
    (top : ∀ i, a i = none ∨ Fits (erase a i) b c (x i))
    (mid : ∀ i, b i = none ∨ Fits a (erase b i) c (y i))
    (bot : ∀ i, c i = none ∨ Fits a b (erase c i) (z i)) :
    attained n j 3 p := by
  refine ⟨[a,b,c], rfl, ⟨?_, deny, ?_⟩, count⟩
  · refine ⟨palette, budget.1, ?_⟩
    rintro d ⟨row, member, i, pin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact in_palette budget.2.1 pin
    · exact in_palette budget.2.2.1 pin
    · exact in_palette budget.2.2.2 pin
  · rintro v ⟨before, after, old, new, ⟨i, d, pin, how⟩, loc, out⟩
    have eq : new = erase old i := funext how
    rw [out, eq]
    have present : old i ≠ none := by rw [pin]; simp
    match before with
    | [] =>
      simp at loc
      obtain ⟨rfl, rfl⟩ := loc
      exact fill ((top i).resolve_left present)
    | [_] =>
      simp at loc
      obtain ⟨rfl, rfl, rfl⟩ := loc
      exact fill ((mid i).resolve_left present)
    | [_, _] =>
      simp at loc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := loc
      exact fill ((bot i).resolve_left present)
    | _ :: _ :: _ :: _ => simp at loc

/-- Transfer a known colour across a single inequality. -/
theorem exclude {x y c : Fin 4} (neq : x ≠ y) (fixed : y = c) : x ≠ c :=
  fun eq => neq (eq.trans fixed.symm)

theorem only0 (x : Fin 4) (a : x ≠ 1) (b : x ≠ 2) (c : x ≠ 3) : x = 0 := by omega
theorem only1 (x : Fin 4) (a : x ≠ 0) (b : x ≠ 2) (c : x ≠ 3) : x = 1 := by omega
theorem only2 (x : Fin 4) (a : x ≠ 0) (b : x ≠ 1) (c : x ≠ 3) : x = 2 := by omega
theorem only3 (x : Fin 4) (a : x ≠ 0) (b : x ≠ 1) (c : x ≠ 2) : x = 3 := by omega
theorem empty (x : Fin 4) (a : x ≠ 0) (b : x ≠ 1) (c : x ≠ 2) (d : x ≠ 3) :
    False := by omega

end Strip.ThreeRows
