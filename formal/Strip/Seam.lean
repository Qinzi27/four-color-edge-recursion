import Strip.Return

/-!
# Completion witnesses at a repeatable seam

A row predicate records the possible last *complete* rows of a prefix.
One checked copy of the ordinary block d reaches a row y. A second
walk from y to itself on d permits arbitrary additional copies. For
an actual grid the same filled copy can be used for both walks when
its first and last rows differ column by column.

The certificate may leave the very first ordinary copy unlooped.
This accommodates the horizontal comb. Different finite cases may
choose different colourings of the same prescribed prefix.
-/

namespace Strip.Seam

open Strip.Return

variable {Row Letter Color : Type}
variable (M : Grid.Machine Row Letter Color)

/-- Complete a suffix v from some permitted last row of the prefix. -/
def Link (p : Row → Prop) (v : List Letter) : Prop :=
  ∃ x y, p x ∧ M.walk x v y ∧ M.stop y

/-- Reach the end of one ordinary block from a permitted last row. -/
def Next (p : Row → Prop) (d : List Letter) (y : Row) : Prop :=
  ∃ x, p x ∧ M.walk x d y

/-- The ordinary block reaches a complete row y that admits a loop.
The same y must also support the final suffix z. -/
def Ready (p : Row → Prop) (d z : List Letter) : Prop :=
  ∃ y t, Next M p d y ∧ M.walk y d y ∧ M.walk y z t ∧ M.stop t

/-- Either loop immediately after the first copy, or check the single-copy
case and use the second copy for the loop in all longer cases. -/
def Positive (p : Row → Prop) (d z : List Letter) : Prop :=
  Ready M p d z ∨
    (Link M (Next M p d) z ∧ Ready M (Next M p d) d z)

/-- Include the case of zero copies too. -/
def AnyCount (p : Row → Prop) (d z : List Letter) : Prop :=
  Link M p z ∧ Positive M p d z

/-- A release outside the repeated portion is already incorporated into
a or z. The remaining part contains a positive number of ordinary blocks. -/
def Outer (a d z : List Letter) : Prop :=
  Positive M (M.ends a) d z

/-- One ordinary copy immediately before the modified block e can loop
at its last row y. The modified block leads from that very row to x. -/
def LeftLoop (a d e : List Letter) (x : Row) : Prop :=
  ∃ y, M.ends (a ++ d) y ∧ M.walk y d y ∧ M.walk y e x

/-- Separate the cases of no ordinary block and at least one ordinary
block before e. After e use the same finite suffix test in each case. -/
def Middle (a d e z : List Letter) : Prop :=
  AnyCount M (M.ends (a ++ e)) d z ∧ AnyCount M (LeftLoop M a d e) d z

variable {M}
variable {p : Row → Prop} {a d e z v : List Letter}

/-- In the concrete rectangular machine, later edges and all conditions
inside the first row stay unchanged. Only the incoming vertical edges
are replaced, exactly as checked by the extra seam in the witness. -/
theorem grid_loop {n j : Nat} {prev first last : Grid.Full n}
    {row : Grid.Pins n} {tail : List (Grid.Pins n)}
    (edge : (Grid.rect n j).edge prev row first)
    (rest : (Grid.rect n j).walk first tail last)
    (seam : ∀ col, last col ≠ first col) :
    (Grid.rect n j).walk last (row :: tail) last :=
  ⟨first, ⟨seam, edge.2⟩, rest⟩

/-- The empty walk and repeated uses of the same loop. -/
theorem laps {x : Row} (loop : M.walk x d x) (k : Nat) :
    M.walk x (copies d k) x := by
  induction k with
  | zero => exact (show x = x from rfl)
  | succ k ih =>
    change M.walk x (d ++ copies d k) x
    exact (M.walk_append d (copies d k) x x).mpr ⟨x, loop, ih⟩

private theorem prepend (h : Link M (Next M p d) v) : Link M p (d ++ v) := by
  obtain ⟨y, t, ⟨x, hx, hxy⟩, hyt, ht⟩ := h
  exact ⟨x, t, hx, (M.walk_append d v x t).mpr ⟨y, hxy, hyt⟩, ht⟩

private theorem finish (h : Link M p v) (start : ∀ x, p x → M.ends a x) :
    M.can (a ++ v) := by
  obtain ⟨x, t, hp, path, ht⟩ := h
  obtain ⟨s, hs, toX⟩ := start x hp
  exact ⟨t, ⟨s, hs, (M.walk_append a v s t).mpr ⟨x, toX, path⟩⟩, ht⟩

private theorem ready (h : Ready M p d z) (k : Nat) :
    Link M p (copies d (k+1) ++ z) := by
  obtain ⟨y, t, hy, loop, last, ht⟩ := h
  change Link M p ((d ++ copies d k) ++ z)
  rw [List.append_assoc]
  apply prepend
  exact ⟨y, t, hy, (M.walk_append (copies d k) z y t).mpr ⟨y, laps loop k, last⟩, ht⟩

private theorem positive (h : Positive M p d z) (k : Nat) :
    Link M p (copies d (k+1) ++ z) := by
  rcases h with loop | ⟨one, two⟩
  · exact ready loop k
  · change Link M p ((d ++ copies d k) ++ z)
    rw [List.append_assoc]
    apply prepend
    cases k with
    | zero => exact one
    | succ k => exact ready two k

private theorem anyCount (h : AnyCount M p d z) (k : Nat) :
    Link M p (copies d k ++ z) := by
  cases k with
  | zero => exact h.1
  | succ k => exact positive h.2 k

/-- A fixed exterior release is extendible at every positive multiplicity. -/
theorem outside (h : Outer M a d z) (k : Nat) :
    M.can (a ++ copies d (k+1) ++ z) := by
  rw [List.append_assoc]
  exact finish (positive h k) (fun _ hx => hx)

/-- A fixed release in e is extendible independently of the number of
ordinary blocks on either side. The modified block is traversed once. -/
theorem inside (h : Middle M a d e z) (i j : Nat) :
    M.can (a ++ copies d i ++ e ++ copies d j ++ z) := by
  rw [List.append_assoc (a ++ copies d i ++ e) (copies d j) z]
  cases i with
  | zero =>
    change M.can ((a ++ [] ++ e) ++ (copies d j ++ z))
    rw [List.append_nil]
    exact finish (anyCount h.1 j) (fun _ hx => hx)
  | succ i =>
    apply finish (anyCount h.2 j)
    rintro x ⟨y, ⟨s, hs, first⟩, loop, last⟩
    change M.ends (a ++ (d ++ copies d i) ++ e) x
    rw [← List.append_assoc a d (copies d i)]
    have more : M.walk s ((a ++ d) ++ copies d i) y :=
      (M.walk_append (a ++ d) (copies d i) s y).mpr ⟨y, first, laps loop i⟩
    exact ⟨s, hs, (M.walk_append ((a ++ d) ++ copies d i) e s x).mpr ⟨y, more, last⟩⟩

end Strip.Seam
