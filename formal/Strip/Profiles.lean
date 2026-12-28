import Strip.Widths

/-!
# From separate bounds to the true gap and its least period

Neither a formula for the gap nor a periodicity assertion is an input.
The finite lower witnesses and the two independent upper inequalities
are the remaining obligations at each width.
-/

namespace Strip.Widths

open Grid

private theorem cast_choice (p : Prop) [Decidable p] (u v : Nat) :
    ((if p then u else v : Nat) : Int) = if p then (u : Int) else (v : Int) := by
  by_cases t : p <;> simp [t]

private theorem subtract15 (m : Nat) (ge : 3 ≤ m) :
    (three15 m : Int) - two15 m = Concrete.gap15 m := by
  by_cases e : m = 3
  · subst m
    decide
  by_cases f : m = 5
  · subst m
    decide
  have left : (three15 m : Int) = ((10*m-8 : Nat) : Int) + (if m = 9 then 2 else 0 : Int) := by
    rw [three15, if_neg e, if_neg f, Int.natCast_add, cast_choice] <;> rfl
  have right : (two15 m : Int) = ((9*m-7 : Nat) : Int) +
      (if m = 7 ∨ m = 21 ∨ m = 35 ∨ m = 63 then 2 else
       if m = 13 ∨ m = 41 then 4 else if m = 19 then 6 else 0 : Int) := by
    rw [two15, if_neg e, if_neg f, Int.natCast_add, extra15]
    simp only [cast_choice] <;> rfl
  rw [left, right, Concrete.gap15, if_neg e, if_neg f]
  omega

private theorem subtract18 (m : Nat) (ge : 3 ≤ m) :
    (three18 m : Int) - two18 m = Concrete.gap18 m := by
  by_cases e : m = 3
  · subst m
    decide
  by_cases f : m = 5
  · subst m
    decide
  have left : (three18 m : Int) = ((12*m-10 : Nat) : Int) +
      (if m = 7 then 1 else if m = 9 then 6 else if m = 15 then 2 else 0 : Int) := by
    rw [three18, if_neg e, if_neg f, Int.natCast_add, bonus18]
    simp only [cast_choice] <;> rfl
  have right : (two18 m : Int) = ((34*(m/3)+2 : Nat) : Int) +
      (if m%3 = 2 then 2 else 0 : Int) +
      (if m = 11 then 6 else if m = 17 then 4 else if m = 23 then 2 else 0 : Int) := by
    rw [two18, if_neg e, if_neg f, Int.natCast_add, Int.natCast_add, extra18]
    simp only [cast_choice] <;> rfl
  rw [left, right, Concrete.gap18, if_neg e, if_neg f]
  omega

/-- Two logically independent upper bounds, directly on the true
maximum sizes at odd heights. They cannot be inferred by subtraction. -/
def Caps (n : Nat) (f g : Nat → Nat) : Prop :=
  ∀ m : Nat, 3 ≤ m → m%2 = 1 → optimum n 2 m ≤ f m ∧ optimum n 3 m ≤ g m

theorem exact15 (w : Inputs) (up : Caps 15 two15 three15)
    (m : Nat) (ge : 3 ≤ m) (odd : m%2 = 1) : gap 15 m = Concrete.gap15 m := by
  obtain ⟨a, b⟩ := lower15 w m ge odd
  obtain ⟨c, d⟩ := up m ge odd
  unfold gap heightMax
  rw [Nat.le_antisymm d b, Nat.le_antisymm c a]
  exact subtract15 m ge

theorem exact18 (w : Inputs) (up : Caps 18 two18 three18)
    (m : Nat) (ge : 3 ≤ m) (odd : m%2 = 1) : gap 18 m = Concrete.gap18 m := by
  obtain ⟨a, b⟩ := lower18 w m ge odd
  obtain ⟨c, d⟩ := up m ge odd
  unfold gap heightMax
  rw [Nat.le_antisymm d b, Nat.le_antisymm c a]
  exact subtract18 m ge

theorem profile15 (w : Inputs) (up : Caps 15 two15 three15) :
    Concrete.Profile (gap 15) 1 1 65 2 2 :=
  Concrete.width15.transfer (exact15 w up)

theorem profile18 (w : Inputs) (up : Caps 18 two18 three18) :
    Concrete.Profile (gap 18) 2 3 25 6 4 :=
  Concrete.width18.transfer (exact18 w up)

end Strip.Widths
