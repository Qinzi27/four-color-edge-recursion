import Strip.Grid
import Strip.Cycles
import Strip.Boxes

/-!
# Simultaneously shortening and lengthening one accepted word

The cost of the two new words adds up to twice the old cost. A common
length shift is chosen using only the number of states. There is no
hypothesis on cycle costs, on irreducibility, or on a pre-existing slope.
-/

namespace Strip.Pump

open Strip.Grid

variable {X A : Type}

/-- The additive objective on words. -/
def weight (cost : A → Nat) (w : List A) : Nat := (w.map cost).sum

theorem weight_append (cost : A → Nat) (u v : List A) :
    weight cost (u ++ v) = weight cost u + weight cost v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih =>
    unfold weight at ih ⊢
    simp only [List.cons_append, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

/-- Both edits leave the end state unchanged. The first word loses
exactly d letters, the second gains d, and their total weight is fixed. -/
def SplitAt (f : X → A → X) (cost : A → Nat) (x : X) (w : List A) (d : Nat) : Prop :=
  ∃ u v : List A,
    u.length + d = w.length ∧
    v.length = w.length + d ∧
    u.foldl f x = w.foldl f x ∧
    v.foldl f x = w.foldl f x ∧
    weight cost u + weight cost v = 2 * weight cost w

/-- A block may be left alone in both words. -/
theorem unchanged (f : X → A → X) (cost : A → Nat) (x : X) (w : List A) :
    SplitAt f cost x w 0 := by
  exact ⟨w, w, rfl, rfl, rfl, rfl, by omega⟩

/-- Once the prefix end state is fixed, the suffix sees the same input
state in all three runs. Thus two disjoint edits can be concatenated. -/
theorem join {f : X → A → X} {cost : A → Nat} {x : X} {p q : List A} {i j : Nat}
    (hp : SplitAt f cost x p i)
    (hq : SplitAt f cost (p.foldl f x) q j) :
    SplitAt f cost x (p ++ q) (i+j) := by
  obtain ⟨p₁, p₂, h₁, h₂, f₁, f₂, c₁⟩ := hp
  obtain ⟨q₁, q₂, h₃, h₄, f₃, f₄, c₂⟩ := hq
  refine ⟨p₁ ++ q₁, p₂ ++ q₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · rw [List.foldl_append, List.foldl_append, f₁, f₃]
  · rw [List.foldl_append, List.foldl_append, f₂, f₄]
  · simp only [weight_append]
    omega

/-- A return to the starting state can be omitted once or traversed twice. -/
theorem edit_loop (f : X → A → X) (cost : A → Nat) (x : X) (u : List A)
    (e : u.foldl f x = x) : SplitAt f cost x u u.length := by
  refine ⟨[], u ++ u, by simp, by simp, ?_, ?_, ?_⟩
  · exact e.symm
  · rw [List.foldl_append]
    exact congrArg (fun y => u.foldl f y) e
  · rw [weight_append]
    have h : weight cost [] = 0 := rfl
    omega

/-- Among the first S+1 prefix states of any S-letter block, two coincide.
The part between them is a loop even when the block begins partway
through the original word. -/
theorem block (f : X → A → X) (cost : A → Nat)
    (states : List X) (cover : ∀ x, x ∈ states) (x : X)
    (w : List A) (size : states.length ≤ w.length) :
    ∃ d, (0 < d ∧ d ≤ states.length) ∧ SplitAt f cost x w d := by
  obtain ⟨i, j, lt, le, same⟩ := Cycles.collision states.length
    (fun k => (w.take k).foldl f x) states rfl (fun _ _ => cover _)
  let p := w.take i
  let u := (w.take j).drop i
  let q := w.drop j
  have pre : p ++ u = w.take j := by
    have h := List.take_append_drop i (w.take j)
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at h
    exact h
  have whole : (p ++ u) ++ q = w := by
    rw [pre]
    exact List.take_append_drop j w
  have hj : (w.take j).length = j := List.length_take_of_le (Nat.le_trans le size)
  have hu : u.length = j - i := by
    unfold u
    rw [List.length_drop, hj]
  have loop : u.foldl f (p.foldl f x) = p.foldl f x := by
    rw [← List.foldl_append, pre]
    exact same.symm
  have mid : SplitAt f cost x (p ++ u) u.length := by
    simpa only [Nat.zero_add] using
      join (unchanged f cost x p) (edit_loop f cost (p.foldl f x) u loop)
  refine ⟨u.length, ⟨by omega, by omega⟩, ?_⟩
  have endEdit := join mid (unchanged f cost ((p ++ u).foldl f x) q)
  rw [whole] at endEdit
  exact endEdit

/-- Find a loop in each of k consecutive disjoint blocks, recording
their lengths in order. Every sublist of the lengths is realisable by
simultaneous edits. The unused final suffix is preserved by both words. -/
theorem blocks (f : X → A → X) (cost : A → Nat)
    (states : List X) (cover : ∀ x, x ∈ states) (k : Nat)
    (x : X) (w : List A) (size : states.length * k ≤ w.length) :
    ∃ ds : List Nat, ds.length = k ∧
      (∀ d ∈ ds, 0 < d ∧ d ≤ states.length) ∧
      ∀ ys : List Nat, ys.Sublist ds → SplitAt f cost x w ys.sum := by
  induction k generalizing x w with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro ys h
    cases h
    exact unchanged f cost x w
  | succ k ih =>
    rw [Nat.mul_succ] at size
    let p := w.take states.length
    let q := w.drop states.length
    have whole : p ++ q = w := List.take_append_drop _ _
    have hp : p.length = states.length := List.length_take_of_le (by omega)
    have hq : states.length * k ≤ q.length := by
      have h := congrArg List.length whole
      rw [List.length_append] at h
      omega
    obtain ⟨d, hd, edit⟩ := block f cost states cover x p (Nat.le_of_eq hp.symm)
    obtain ⟨ds, len, bound, tail⟩ := ih (p.foldl f x) q hq
    refine ⟨d :: ds, by simp [len], ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | mem
      · exact hd
      · exact bound t mem
    · intro ys sel
      rw [← whole]
      cases sel with
      | cons _ sub =>
        simpa only [Nat.zero_add] using
          join (unchanged f cost x p) (tail _ sub)
      | cons₂ _ sub =>
        rw [List.sum_cons]
        exact join edit (tail _ sub)

/-- The uniform even shift works for every sufficiently long word at
every starting state. No numerical optimum is used here. -/
theorem uniform (f : X → A → X) (cost : A → Nat)
    (states : List X) (cover : ∀ x, x ∈ states) (x : X)
    (w : List A)
    (size : states.length * (states.length * Boxes.period states.length) ≤ w.length) :
    SplitAt f cost x w (Boxes.period states.length) := by
  have hs : 0 < states.length := by
    have mem := cover x
    cases states with
    | nil => cases mem
    | cons y ys => simp
  obtain ⟨ds, len, bound, edit⟩ := blocks f cost states cover
    (states.length * Boxes.period states.length) x w size
  obtain ⟨ys, sub, sum⟩ := Boxes.choose states.length ds bound (Nat.le_of_eq len.symm) hs
  rw [← sum]
  exact edit ys sub

/-- Discrete convexity for the actual framed-grid optimum, on a fixed
stride. Both edited lengths are positive, so both maxima are attained.
All inequalities are obtained from the exact language theorem. -/
theorem convex (n j : Nat) (hn : 0 < n) (hj : 0 < j) :
    ∃ L B : Nat, 0 < L ∧ L % 2 = 0 ∧ ∀ m, B ≤ m →
      2 * optimum n j (m+L) ≤ optimum n j m + optimum n j (m+L+L) := by
  obtain ⟨states, cover⟩ := state_covers (full_covers n) (Covers.fin 4)
  let L := Boxes.period states.length
  let B := states.length * (states.length * L) + 1
  refine ⟨L, B, Boxes.period_pos states.length, Boxes.period_even states.length, ?_⟩
  intro m hm
  have pos : 0 < m := by unfold B at hm; omega
  have size : states.length * (states.length * L) ≤ m := by
    unfold B at hm
    omega
  obtain ⟨w, len, ok, val⟩ := (optimum_accept n j (m+L) hn hj (by omega)).1
  have hw : states.length * (states.length * L) ≤ w.length := by omega
  obtain ⟨u, v, lu, lv, fu, fv, eq⟩ := uniform (rect n j).step pinCount
    states cover (rect n j).start w hw
  change u.length + L = w.length at lu
  change v.length = w.length + L at lv
  change countWord u + countWord v = 2 * countWord w at eq
  have lo := (optimum_accept n j m hn hj pos).2 u (by omega) (by rw [fu]; exact ok)
  have hi := (optimum_accept n j (m+L+L) hn hj (by omega)).2 v
    (by omega) (by rw [fv]; exact ok)
  omega

end Strip.Pump
