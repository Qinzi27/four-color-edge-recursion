import Strip.Tight

/-!
# Sliding the omitted vertex

If x is missing, only one neighbour uses the colour of y. Copy that
colour to x and omit y. We keep the unused value at y as well, so the
induction on a path needs no special last-index convention.
-/

namespace Strip.Slide

open Grid Prune Cells Cost Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {x y : Cell n} {g : Cell n → Fin 4} {f : Nat → Cell n} {k : Nat}

theorem move (K : Critical w T) (hx : x ∈ T) (hy : y ∈ T)
    (adj : Touch x y) (hg : Paint w (T.erase x) g) :
    ∃ u, Paint w (T.erase y) u ∧ u x = g y ∧ ∀ z, z ≠ x → u z = g z := by
  let u : Cell n → Fin 4 := fun z => if z = x then g y else g z
  have atX : u x = g y := if_pos rfl
  have keep (z : Cell n) (ne : z ≠ x) : u z = g z := if_neg ne
  have iy := (other K hx y).mpr ⟨Or.inr hy, Ne.symm (apart adj)⟩
  have old (q : Cell n) (iq : Inside w (T.erase y) q) (ne : q ≠ x) :
      Inside w (T.erase x) q :=
    (other K hx q).mpr ⟨((other K hy q).mp iq).1, ne⟩
  have safe (q : Cell n) (iq : Inside w (T.erase y) q) (step : Touch x q) :
      u x ≠ u q := by
    have ne := Ne.symm (apart step)
    rw [atX, keep q ne]
    intro same
    exact ((other K hy q).mp iq).2
      (Tight.distinct K hx hg (old q iq ne) iy step adj same.symm)
  refine ⟨u, ?_, atX, keep⟩
  constructor
  · intro q c loc
    have ne : q ≠ x := fun e => (K.sub x hx).2 ⟨c, e ▸ loc⟩
    exact (keep q ne).trans (hg.pin q c loc)
  · intro q r iq ir step
    by_cases qe : q = x
    · subst q
      exact safe r ir step
    by_cases re : r = x
    · subst r
      exact Ne.symm (safe q iq (Core.flip step))
    rw [keep q qe, keep r re]
    exact hg.edge q r (old q iq qe) (old r ir re) step
  · intro q iq side
    by_cases qe : q = x
    · subst q
      rw [atX]
      exact Tight.avoidsFrame K hx hg side adj iy
    rw [keep q qe]
    exact hg.border q (old q iq qe) side

/-- The two endpoints are the only vertices of the path touching x.
No assumption about chords between interior vertices is needed. -/
structure Ring (T : List (Cell n)) (x : Cell n) (f : Nat → Cell n) (k : Nat) : Prop where
  pos : 0 < k
  root : x ∈ T
  nodes : ∀ i, i ≤ k → f i ∈ T
  away : ∀ i, i ≤ k → f i ≠ x
  inj : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j
  first : Touch x (f 0)
  last : Touch x (f k)
  edges : ∀ i, i < k → Touch (f i) (f (i+1))
  clear : ∀ i, 0 < i → i < k → ¬ Touch x (f i)

theorem rotate (K : Critical w T) (R : Ring T x f k) (hg : Paint w (T.erase x) g) :
    ∃ u, Paint w (T.erase x) u ∧ (∀ i, i < k → u (f i) = g (f (i+1))) ∧
      u (f k) = g (f 0) ∧ ∀ y, Touch x y → y ≠ f 0 → y ≠ f k → u y = g y := by
  have spare (i : Nat) (le : i ≤ k) (q : Cell n) (adj : Touch x q)
      (left : q ≠ f 0) (right : q ≠ f k) : q ≠ f i := by
    intro e
    subst q
    have lo : i ≠ 0 := fun a => left (congrArg f a)
    have hi : i ≠ k := fun a => right (congrArg f a)
    exact R.clear i (by omega) (by omega) adj
  have path (j : Nat) (le : j ≤ k) :
      ∃ u, Paint w (T.erase (f j)) u ∧ u x = g (f 0) ∧
        (∀ i, i < j → u (f i) = g (f (i+1))) ∧
        (∀ i, j ≤ i → i ≤ k → u (f i) = g (f i)) ∧
        ∀ q, Touch x q → q ≠ f 0 → q ≠ f k → u q = g q := by
    induction j with
    | zero =>
      obtain ⟨u, ok, eq, keep⟩ := move K R.root (R.nodes 0 le) R.first hg
      exact ⟨u, ok, eq, fun i lt => by omega, fun i _ hi => keep _ (R.away i hi),
        fun q adj _ _ => keep q (Ne.symm (apart adj))⟩
    | succ j ih =>
      have jl : j ≤ k := by omega
      obtain ⟨u, ok, eq, past, future, rest⟩ := ih jl
      obtain ⟨v, hv, step, keep⟩ := move K (R.nodes j jl) (R.nodes (j+1) le)
        (R.edges j le) ok
      have diff (i : Nat) (ik : i ≤ k) (ne : i ≠ j) : f i ≠ f j :=
        fun same => ne (R.inj i j ik jl same)
      refine ⟨v, hv, (keep x (Ne.symm (R.away j jl))).trans eq, ?_, ?_, ?_⟩
      · intro i lt
        by_cases same : i = j
        · subst i
          exact step.trans (future (j+1) (by omega) le)
        · exact (keep _ (diff i (by omega) same)).trans (past i (by omega))
      · intro i ji ik
        exact (keep _ (diff i ik (by omega))).trans (future i (by omega) ik)
      · intro q adj l r
        exact (keep q (spare j jl q adj l r)).trans (rest q adj l r)
  obtain ⟨u, ok, eq, past, _, rest⟩ := path k (Nat.le_refl k)
  obtain ⟨v, hv, step, keep⟩ := move K (R.nodes k (Nat.le_refl k)) R.root
    (Core.flip R.last) ok
  refine ⟨v, hv, ?_, step.trans eq, ?_⟩
  · intro i lt
    have ne : f i ≠ f k := fun same => (Nat.ne_of_lt lt)
      (R.inj i k (by omega) (Nat.le_refl _) same)
    exact (keep _ ne).trans (past i lt)
  · intro q adj l r
    exact (keep q r).trans (rest q adj l r)

end Strip.Slide
