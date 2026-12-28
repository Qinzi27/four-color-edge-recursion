import Std

/-!
# Unit resolution on the four colours of a cell

Cells and colours are decoded, so the proof is independent of the file
format and the numbering of the cells. 'ban' includes the side frame and
the two partially specified interfaces of a segment. In particular a dot
at an interface creates no ban. Each reason is one local input clause.
The check of integer indexes and archived data is external to this module.
-/

namespace Strip.Resolution

structure Instance (Cell : Type) where
  pin : Cell → Fin 4 → Prop
  ban : Cell → Fin 4 → Prop
  adjacent : Cell → Cell → Prop

variable {Cell : Type}

def Valid (I : Instance Cell) (g : Cell → Fin 4) : Prop :=
  (∀ x c, I.pin x c → g x = c) ∧
  (∀ x c, I.ban x c → g x ≠ c) ∧
  (∀ x y, I.adjacent x y → g x ≠ g y)

inductive Lit (Cell : Type) where
  | pos : Cell → Fin 4 → Lit Cell
  | neg : Cell → Fin 4 → Lit Cell

open Lit

def flip : Lit Cell → Lit Cell
  | pos x c => neg x c
  | neg x c => pos x c

def Holds (g : Cell → Fin 4) : Lit Cell → Prop
  | pos x c => g x = c
  | neg x c => g x ≠ c

theorem clash {g : Cell → Fin 4} {l : Lit Cell} (h : Holds g l)
    (other : Holds g (flip l)) : False := by
  cases l with
  | pos x c => exact other h
  | neg x c => exact h other

/-- Exactly the five kinds of initial clauses. At least one colour is
expressed by a list covering the four possible positive literals. -/
inductive Input (I : Instance Cell) : List (Lit Cell) → Prop where
  | total (x : Cell) (C : List (Lit Cell)) :
      (∀ c, pos x c ∈ C) → Input I C
  | unique (x : Cell) (c d : Fin 4) :
      c ≠ d → Input I [neg x c, neg x d]
  | prescribed (x : Cell) (c : Fin 4) :
      I.pin x c → Input I [pos x c]
  | forbidden (x : Cell) (c : Fin 4) :
      I.ban x c → Input I [neg x c]
  | edge (x y : Cell) (c : Fin 4) :
      I.adjacent x y → Input I [neg x c, neg y c]

variable {I : Instance Cell} {g : Cell → Fin 4}
variable {C U : List (Lit Cell)}

theorem input_true (v : Valid I g) (h : Input I C) :
    ∃ l ∈ C, Holds g l := by
  cases h with
  | total x clause covers => exact ⟨pos x (g x), covers (g x), rfl⟩
  | unique x c d different =>
    by_cases eq : g x = c
    · exact ⟨neg x d, by simp, fun h => different (eq.symm.trans h)⟩
    · exact ⟨neg x c, by simp, eq⟩
  | prescribed x c pinned => exact ⟨pos x c, by simp, v.1 x c pinned⟩
  | forbidden x c banned => exact ⟨neg x c, by simp, v.2.1 x c banned⟩
  | edge x y c adj =>
    by_cases eq : g x = c
    · exact ⟨neg y c, by simp, fun h => v.2.2 x y adj (eq.trans h.symm)⟩
    · exact ⟨neg x c, by simp, eq⟩

/-- U stores the earlier units in reverse chronological order. A reason
clause has a single remaining literal after the indicated deletions. -/
inductive Trace (I : Instance Cell) : List (Lit Cell) → Prop where
  | start : Trace I []
  | step {old : List (Lit Cell)} {reason : List (Lit Cell)} {l : Lit Cell} :
      Trace I old → Input I reason → l ∈ reason →
      (∀ t ∈ reason, t = l ∨ flip t ∈ old) → Trace I (l :: old)

theorem sound (v : Valid I g) (h : Trace I U) :
    ∀ l ∈ U, Holds g l := by
  induction h with
  | start => simp
  | step earlier reason kept removed ih =>
    intro l member
    rcases List.mem_cons.mp member with eq | old
    · subst l
      obtain ⟨t, present, trueLit⟩ := input_true v reason
      rcases removed t present with same | gone
      · rw [← same]
        exact trueLit
      · exact False.elim (clash trueLit (ih _ gone))
    · exact ih l old

/-- Every literal of the final input clause has been eliminated. -/
theorem refute (h : Trace I U) (reason : Input I C)
    (empty : ∀ t ∈ C, flip t ∈ U) : ¬ ∃ g, Valid I g := by
  rintro ⟨g, v⟩
  obtain ⟨t, present, trueLit⟩ := input_true v reason
  exact clash trueLit (sound v h _ (empty t present))

/-- A partial interface records only the positively proved units. -/
theorem forced (h : Trace I U) (v : Valid I g) {x : Cell} {c : Fin 4}
    (member : pos x c ∈ U) : g x = c :=
  sound v h _ member

end Strip.Resolution
