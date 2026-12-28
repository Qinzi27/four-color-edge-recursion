import Strip.Grid

/-!
# Upper certificates for the framed grid maximum

There are two separate implications. A feasible potential bounds the
weight of every terminal path in a relaxed scan. A repeated complete
state of a deterministic scan extends finitely many rejections forever.

The scan and the grid are kept distinct. In each application a coverage
hypothesis must explain why a real minimal obstruction violating the
claimed bound would be retained by the scan. This includes the soundness
of any pruning, relabelling, cutoffs and palette reduction. No concrete
transition table, potential or equality of stored cost maps is assumed
by the definitions.
-/

namespace Strip.Upper

open Strip.Grid

variable {State : Type}

/-- A state may encode a residue class and any other frontier data.
The seed can represent a whole initial segment. An ordinary step adds
one row. The final row is always charged separately. Multiple weights
for the same ordered pair of states are permitted. -/
structure Scan (State : Type) where
  seed : Nat → State → Nat → Prop
  edge : Nat → State → State → Nat → Prop
  last : Nat → State → Nat → Prop

/-- Prefix S h x p means a legal prefix of h rows with p pins ends at x. -/
inductive Prefix (S : Scan State) : Nat → State → Nat → Prop where
  | start {h x p} : S.seed h x p → Prefix S h x p
  | step {h x y p c} :
      Prefix S h x p → S.edge h x y c → Prefix S (h+1) y (p+c)

/-- A terminal path of total length m and total weight p. -/
def Terminal (S : Scan State) (m p : Nat) : Prop :=
  ∃ h x q c, Prefix S h x q ∧ S.last h x c ∧ m = h+1 ∧ p = q+c

/-- Signed normalization. In a positive-denominator application, a/b
is the subtracted slope. -/
def score (a b : Int) (m p : Nat) : Int := b * (p : Int) - a * (m : Int)

theorem score_step (a b : Int) (h p c : Nat) :
    score a b (h+1) (p+c) = score a b h p + score a b 1 c := by
  unfold score
  rw [Int.natCast_add p c, Int.natCast_add h 1, Int.mul_add b, Int.mul_add a]
  omega

/-- Only entries marked live have finite potentials. Closure ensures a
reachable finite entry can never lead to a missing entry on a legal step.
B may depend on the final height, for instance through its residue. -/
structure Potential (S : Scan State) (a b : Int) (live : Nat → State → Prop)
    (D : Nat → State → Int) (B : Nat → Int) : Prop where
  initial : ∀ h x p, S.seed h x p → live h x ∧ score a b h p ≤ D h x
  advance : ∀ h x y c, live h x → S.edge h x y c →
    live (h+1) y ∧ D h x + score a b 1 c ≤ D (h+1) y
  finish : ∀ h x c, live h x → S.last h x c →
    D h x + score a b 1 c ≤ B (h+1)

variable {S : Scan State} {a b : Int} {live : Nat → State → Prop}
variable {D : Nat → State → Int} {B : Nat → Int}

/-- Induct on the actual path. The prefix at the seed can be nonempty. -/
theorem prefix_bound (cert : Potential S a b live D B)
    {h p : Nat} {x : State} (path : Prefix S h x p) :
    live h x ∧ score a b h p ≤ D h x := by
  induction path with
  | start initial => exact cert.initial _ _ _ initial
  | step previous edge ih =>
    obtain ⟨reached, le⟩ := ih
    obtain ⟨nextLive, nextBound⟩ := cert.advance _ _ _ _ reached edge
    refine ⟨nextLive, ?_⟩
    rw [score_step]
    omega

/-- After adding the final row the potential cancels at the last cut. -/
theorem terminal_bound (cert : Potential S a b live D B)
    {m p : Nat} (path : Terminal S m p) : score a b m p ≤ B m := by
  obtain ⟨h, x, q, c, walk, last, rfl, rfl⟩ := path
  obtain ⟨reached, le⟩ := prefix_bound cert walk
  have finish := cert.finish h x c reached last
  rw [score_step]
  omega

/-- The graph can be a relaxation. Only boards strictly exceeding the
bound need representation. A path of at least their normalized score
suffices, even if parallel edges were maximized. -/
def Represents (S : Scan State) (n j m : Nat) (a b : Int) (bound : Int) : Prop :=
  ∀ w : List (Pins n), w.length = m → (rect n j).minimal w →
    bound < score a b m (countWord w) →
      ∃ p, Terminal S m p ∧ score a b m (countWord w) ≤ score a b m p

theorem board_scaled {n j m : Nat} (hn : 0 < n) (hj : 0 < j) (hm : 0 < m)
    (cert : Potential S a b live D B) (cover : Represents S n j m a b (B m)) :
    score a b m (optimum n j m) ≤ B m := by
  obtain ⟨w, len, minimal, value⟩ := (optimum_spec n j m hn hj hm).1
  rw [← value]
  by_cases high : B m < score a b m (countWord w)
  · obtain ⟨p, path, le⟩ := cover w len minimal high
    have upper := terminal_bound cert path
    omega
  · omega

/-- A strict comparison at the next integer is enough. No real division
or rounding conventions enter this bound on the actual board maximum. -/
theorem board_potential {n j m limit : Nat} (hn : 0 < n) (hj : 0 < j) (hm : 0 < m)
    (cert : Potential S a b live D B) (cover : Represents S n j m a b (B m))
    (positive : 0 < b) (threshold : B m < score a b m (limit+1)) :
    optimum n j m ≤ limit := by
  have upper := board_scaled hn hj hm cert cover
  by_cases le : optimum n j m ≤ limit
  · exact le
  · have pins : ((limit+1 : Nat) : Int) ≤ (optimum n j m : Int) := by omega
    have mult := Int.mul_le_mul_of_nonneg_left pins (Int.le_of_lt positive)
    unfold score at upper threshold
    omega

/-! ## Rejection by equality of two complete maps -/

/-- The state includes the entire mapping and its phase. The next-state
law is required only in the homogeneous part starting at h. The integer
start is the first height for which the rejection claim is needed. -/
structure Closure (f : Nat → State) (hit : State → Prop) (start h t : Nat) : Prop where
  ordered : start ≤ h
  positive : 0 < t
  deterministic : ∀ u v, h ≤ u → h ≤ v → f u = f v → f (u+1) = f (v+1)
  same : f (h+t) = f h
  checked : ∀ i, start ≤ i → i < h+t → ¬ hit (f i)

variable {f : Nat → State} {hit : State → Prop} {start h t : Nat}

/-- The same full-state equality holds at every later pair of indices.
Equality of cardinalities or hashes would not provide the base case. -/
theorem repeat_tail (cert : Closure f hit start h t) (i : Nat) (hi : h ≤ i) :
    f (i+t) = f i := by
  have shift (k : Nat) : f (h+t+k) = f (h+k) := by
    induction k with
    | zero => exact cert.same
    | succ k ih => exact cert.deterministic (h+t+k) (h+k) (by omega) (by omega) ih
  have eq := shift (i-h)
  rw [show h+t+(i-h) = i+t by omega, show h+(i-h) = i by omega] at eq
  exact eq

/-- A finite prefix and one complete period of negative tests suffice.
An odd-only scan may include its parity in the state and declare hits
impossible at the other parity. -/
theorem reject_tail (cert : Closure f hit start h t) :
    ∀ i : Nat, start ≤ i → ¬ hit (f i) := by
  have order := cert.ordered
  have pos := cert.positive
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro eligible
    by_cases short : i < h+t
    · exact cert.checked i eligible short
    · have eq := repeat_tail cert (i-t) (by omega)
      rw [show i-t+t = i by omega] at eq
      rw [eq]
      exact ih (i-t) (by omega) (by omega)

variable {Palette : Type} {Map : Palette → Type}
variable {maps : ∀ p : Palette, Nat → Map p} {accept : ∀ p : Palette, Map p → Prop}
variable {base stride : Palette → Nat}

/-- Separate scans can have different map types, transient lengths and
periods. An above-limit board need only survive in one scan. -/
theorem board_repetition {n j m limit : Nat} (hn : 0 < n) (hj : 0 < j) (hm : 0 < m)
    (eligible : start ≤ m)
    (cert : ∀ p, Closure (maps p) (accept p) start (base p) (stride p))
    (cover : ∀ w : List (Pins n), w.length = m → (rect n j).minimal w →
       limit < countWord w → ∃ p, accept p (maps p m)) :
    optimum n j m ≤ limit := by
  obtain ⟨w, len, minimal, value⟩ := (optimum_spec n j m hn hj hm).1
  rw [← value]
  by_cases high : limit < countWord w
  · obtain ⟨p, accepted⟩ := cover w len minimal high
    exact False.elim (reject_tail (cert p) m eligible accepted)
  · omega

/-- Algebraic cost 2mn+2-3p. Identifying this expression with the cost
of a concrete geometric encoding is an obligation of the coverage proof. -/
def cost (n m p : Nat) : Int := 2 * (m : Int) * (n : Int) + 2 - 3 * (p : Int)

/-- A budget covering the cost at limit+1 also covers all larger counts.
A scan need only retain real witnesses below the selected cost ceiling. -/
theorem board_cost {n j m limit : Nat} {budget : Int}
    (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) (eligible : start ≤ m)
    (cert : ∀ p, Closure (maps p) (accept p) start (base p) (stride p))
    (threshold : cost n m (limit+1) ≤ budget)
    (cover : ∀ w : List (Pins n), w.length = m → (rect n j).minimal w →
       cost n m (countWord w) ≤ budget → ∃ p, accept p (maps p m)) :
    optimum n j m ≤ limit := by
  apply board_repetition (limit := limit) hn hj hm eligible cert
  intro w len minimal high
  apply cover w len minimal
  unfold cost at threshold ⊢
  omega

end Strip.Upper
