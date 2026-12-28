import Strip.Grid

/-!
# Two-way cut certificates for a block repeated a positive number of times

A cut is placed just after a complete row. Its state is that actual row.
The forward predicate describes necessary facts established by the prefix.
The return predicate describes necessary facts on the same row imposed by
a suffix. Both may forget arbitrary information. In particular a prescribed
colour just *below* the cut means that the cut row must avoid that colour in
the corresponding column.

For the wide-board certificates, let F encode the forward forced colours
and G encode the restrictions from the first row of the next block. The
abstract proof below takes the local implications as inputs. The finite
domain computations used to establish them are separate.
-/

namespace Strip.Return

def copies {α : Type} (d : List α) : Nat → List α
  | 0 => []
  | i+1 => d ++ copies d i

/-- We can also peel off the last copy. -/
theorem copies_snoc {α : Type} (d : List α) (k : Nat) :
    copies d (k+1) = copies d k ++ d := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    change d ++ copies d (k+1) = (d ++ copies d k) ++ d
    rw [ih, List.append_assoc]

variable {Row Letter Color : Type}

/-- A establishes F, and D preserves F. A final DZ forces G if the
preceding cut satisfies F. Every earlier D transmits G backwards under F.
Only cuts actually reached by A need to be incompatible with G. -/
def Cut (M : Grid.Machine Row Letter Color) (a d z : List Letter) : Prop :=
  ∃ F G : Row → Prop,
    (∀ x, M.ends a x → F x) ∧
    (∀ x y, F x → M.walk x d y → F y) ∧
    (∀ x y, F x → M.walk x (d ++ z) y → M.stop y → G x) ∧
    (∀ x y, F x → M.walk x d y → G y → G x) ∧
    (∀ x, M.ends a x → G x → False)

variable {M : Grid.Machine Row Letter Color} {a d z : List Letter}

/-- The induction parameter counts the copies in front of the mandatory
last copy. No assertion about a board with zero copies is required. -/
theorem blocked (h : Cut M a d z) (k : Nat) :
    ¬ M.can (a ++ copies d (k+1) ++ z) := by
  obtain ⟨F, G, start, forwardStep, lastBlock, backStep, exclude⟩ := h
  have pull (j : Nat) :
      ∀ x y, F x → M.walk x (copies d (j+1) ++ z) y → M.stop y → G x := by
    induction j with
    | zero =>
      intro x y fx path terminal
      have tail : M.walk x (d ++ z) y := by
        simpa [copies] using path
      exact lastBlock x y fx tail terminal
    | succ j ih =>
      intro x y fx path terminal
      change M.walk x ((d ++ copies d (j+1)) ++ z) y at path
      rw [List.append_assoc] at path
      obtain ⟨r, block, tail⟩ :=
        (M.walk_append d (copies d (j+1) ++ z) x y).mp path
      have fr := forwardStep x r fx block
      have gr := ih r y fr tail terminal
      exact backStep x r fx block gr
  rintro ⟨y, ⟨s, init, path⟩, terminal⟩
  rw [List.append_assoc] at path
  obtain ⟨x, head, tail⟩ := (M.walk_append a (copies d (k+1) ++ z) s y).mp path
  have reach : M.ends a x := ⟨s, init, head⟩
  exact exclude x reach (pull k x y (start x reach) tail terminal)

/-- A forward-only invariant suffices when the suffix DZ is already
impossible from every row satisfying F. The return predicate is empty. -/
theorem Cut.forward (F : Row → Prop)
    (start : ∀ x, M.ends a x → F x)
    (step : ∀ x y, F x → M.walk x d y → F y)
    (close : ∀ x y, F x → M.walk x (d ++ z) y → M.stop y → False) :
    Cut M a d z :=
  ⟨F, fun _ => False, start, step, close, fun _ _ _ _ h => h, fun _ _ h => h⟩

/-- A backward-only invariant starting at Z, for example the width-15
three-colour family. The final clash uses AD. Work in the original
orientation, with the true input row of each suffix as the argument of G.
The extra existential shifts the mandatory copy of D to the prefix. -/
theorem Cut.backward (G : Row → Prop)
    (finish : ∀ x y, M.walk x z y → M.stop y → G x)
    (step : ∀ x y, M.walk x d y → G y → G x)
    (close : ∀ x y, M.ends a x → M.walk x d y → G y → False) :
    Cut M a d z := by
  refine ⟨fun _ => True, fun x => ∃ y, M.walk x d y ∧ G y,
      fun _ _ => True.intro, fun _ _ _ _ => True.intro, ?_, ?_, ?_⟩
  · intro x y _ path terminal
    obtain ⟨r, block, tail⟩ := (M.walk_append d z x y).mp path
    exact ⟨r, block, finish r y tail terminal⟩
  · rintro x y _ block ⟨r, nextBlock, gr⟩
    exact ⟨y, block, step y r nextBlock gr⟩
  · rintro x reach ⟨y, block, gy⟩
    exact close x y reach block gy

/-- With arbitrary predicates, these cut conditions also follow from
universal nonextendibility. Use the union of the actual prefix endpoint
sets as F. This converse supplies no size bound on a compact certificate. -/
theorem cut_iff :
    Cut M a d z ↔ ∀ k : Nat, ¬ M.can (a ++ copies d (k+1) ++ z) := by
  constructor
  · exact fun h k => blocked h k
  · intro impossible
    apply Cut.forward (fun x => ∃ k : Nat, M.ends (a ++ copies d k) x)
    · intro x reach
      exact ⟨0, by simpa [copies] using reach⟩
    · rintro x y ⟨k, s, init, path⟩ block
      refine ⟨k+1, s, init, ?_⟩
      rw [copies_snoc, ← List.append_assoc]
      exact (M.walk_append (a ++ copies d k) d s y).mpr ⟨x, path, block⟩
    · rintro x y ⟨k, s, init, path⟩ tail terminal
      apply impossible k
      refine ⟨y, ⟨s, init, ?_⟩, terminal⟩
      rw [copies_snoc, ← List.append_assoc a (copies d k) d,
          List.append_assoc (a ++ copies d k) d z]
      exact (M.walk_append (a ++ copies d k) (d ++ z) s y).mpr ⟨x, path, tail⟩

end Strip.Return
