import Strip.Slide

/-!
# Excluding cycles by moving one hole

Let x be the missing cell and f(0), ..., f(k) a simple path between
two of its neighbours that avoids all its other neighbours. The grid
forces k even. Sliding the hole once around this cycle rotates the path
colours and swaps the endpoint colours. Induction over the path, with
the colouring universally quantified, would then force equal endpoint
colours. The argument requires no list-colouring classification theorem.
-/

namespace Strip.Acyclic

open Grid Prune Cost Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {x : Cell n} {f : Nat → Cell n} {k : Nat} {g : Cell n → Fin 4}

private def shade (x : Cell n) : Nat := (x.1 + x.2.val) % 2

private theorem small (x : Cell n) : shade x < 2 :=
  Nat.mod_lt _ (by decide)

private theorem opposite {y : Cell n} (adj : Touch x y) : shade x ≠ shade y := by
  unfold shade
  rcases adj with (⟨row, col⟩ | ⟨row, col⟩) | (⟨row, col⟩ | ⟨row, col⟩)
  · rw [col]
    omega
  · omega
  · rw [col]
    omega
  · omega

/-- Both ends have the opposite chessboard shade to the same cell x. -/
theorem even (R : Slide.Ring T x f k) : k % 2 = 0 := by
  have base := small (f 0)
  have alt (i : Nat) (hi : i ≤ k) : shade (f i) = shade (f 0) ↔ i % 2 = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have step := opposite (R.edges i (by omega))
      have a := small (f i)
      have b := small (f (i+1))
      omega
  apply (alt k (Nat.le_refl _)).mp
  have a := opposite R.first
  have b := opposite R.last
  have c := small x
  have d := small (f k)
  omega

private theorem present (K : Critical w T) (R : Slide.Ring T x f k)
    (i : Nat) (hi : i ≤ k) : Inside w (T.erase x) (f i) :=
  (Core.other K R.root _).mpr ⟨Or.inr (R.nodes i hi), R.away i hi⟩

private theorem unequal (K : Critical w T) (R : Slide.Ring T x f k)
    (hg : Paint w (T.erase x) g) : g (f 0) ≠ g (f k) := by
  intro eq
  have same := Tight.distinct K R.root hg (present K R 0 (Nat.zero_le _))
    (present K R k (Nat.le_refl _)) R.first R.last eq
  have zero := R.inj 0 k (Nat.zero_le _) (Nat.le_refl _) same
  exact (Nat.ne_of_lt R.pos) zero

/-- After rotation the old last colour has only one place to go.
It was absent on the frame and on every other fixed neighbour. -/
private theorem swap (K : Critical w T) (R : Slide.Ring T x f k)
    (hg : Paint w (T.erase x) g) :
    ∃ u, Paint w (T.erase x) u ∧
      (∀ i, i < k → u (f i) = g (f (i+1))) ∧
      u (f 0) = g (f k) ∧ u (f k) = g (f 0) := by
  obtain ⟨u, hu, move, last, fixed⟩ := Slide.rotate K R hg
  refine ⟨u, hu, move, ?_, last⟩
  have endIn := present K R k (Nat.le_refl _)
  rcases Core.covered K R.root hu (g (f k)) with ⟨side, eq⟩ | ⟨y, xy, iy, eq⟩
  · exact False.elim (Tight.avoidsFrame K R.root hg side R.last endIn eq)
  · by_cases first : y = f 0
    · rw [first] at eq
      exact eq
    have ne : y ≠ f k := by
      intro e
      rw [e, last] at eq
      exact unequal K R hg eq
    rw [fixed y xy first ne] at eq
    exact False.elim (ne (Tight.distinct K R.root hg iy endIn xy R.last eq))

theorem noRing (K : Critical w T) (R : Slide.Ring T x f k) : False := by
  have alt (i : Nat) (hi : i ≤ k) : ∀ g, Paint w (T.erase x) g →
      (i % 2 = 0 → g (f i) = g (f 0)) ∧ (i % 2 = 1 → g (f i) = g (f k)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro g hg
      obtain ⟨u, hu, move, first, last⟩ := swap K R hg
      obtain ⟨ev, od⟩ := ih (by omega) u hu
      have shifted := move i (by omega)
      constructor
      · intro parity
        exact shifted.symm.trans ((od (by omega)).trans last)
      · intro parity
        exact shifted.symm.trans ((ev (by omega)).trans first)
  obtain ⟨g, hg⟩ := K.drop x R.root
  exact unequal K R hg ((alt k (Nat.le_refl _) g hg).1 (even R)).symm

private theorem earliest {P : Nat → Prop} (k : Nat) (pos : 0 < k) (hit : P k) :
    ∃ t, 0 < t ∧ t ≤ k ∧ P t ∧ ∀ i, 0 < i → i < t → ¬ P i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases prior : ∃ i, 0 < i ∧ i < k ∧ P i
    · obtain ⟨i, hp, lt, yes⟩ := prior
      obtain ⟨t, tp, ti, found, clear⟩ := ih i lt hp yes
      exact ⟨t, tp, by omega, found, clear⟩
    · exact ⟨k, pos, Nat.le_refl _, hit, fun i hp lt yes => prior ⟨i, hp, lt, yes⟩⟩

/-- Any simple cycle can be shortened at the earliest return to a
neighbour of x. Chords that avoid x do not affect the rotation. -/
theorem noCycle (K : Critical w T) {x : Cell n} {f : Nat → Cell n} {k : Nat}
    (pos : 0 < k) (root : x ∈ T) (nodes : ∀ i, i ≤ k → f i ∈ T)
    (away : ∀ i, i ≤ k → f i ≠ x)
    (inj : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j)
    (first : Touch x (f 0)) (last : Touch x (f k))
    (edges : ∀ i, i < k → Touch (f i) (f (i+1))) : False := by
  obtain ⟨t, tp, tk, back, clear⟩ := earliest (P := fun i => Touch x (f i)) k pos last
  exact noRing (x := x) (f := f) (k := t) K ⟨tp, root,
    fun i hi => nodes i (by omega), fun i hi => away i (by omega),
    fun i j hi hj => inj i j (by omega) (by omega), first, back,
    fun i hi => edges i (by omega), clear⟩

end Strip.Acyclic
