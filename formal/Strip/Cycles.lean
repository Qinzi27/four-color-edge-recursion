import Std

/-!
# Finite trajectories and the divisibility obstruction

One step of a trajectory need not be a total function on the ambient
space. It suffices that equal states occurring in the trajectory have
equal successors. The covering list need not be duplicate-free.
-/

namespace Strip.Cycles

/-- A trajectory of n + 1 observations in a cover of length n repeats.
We remove a single occurrence of the first observation from the cover.
If this value never reappears, the shortened cover still works for the
remaining observations. No equality test on the state space is needed. -/
theorem collision {α : Type} (n : Nat) (f : Nat → α) (xs : List α)
    (size : xs.length = n) (cover : ∀ i, i ≤ n → f i ∈ xs) :
    ∃ i j : Nat, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f xs with
  | zero =>
    have h := cover 0 (Nat.le_refl 0)
    rw [List.length_eq_zero_iff.mp size] at h
    cases h
  | succ n ih =>
    by_cases hit : ∃ j : Nat, j ≤ n ∧ f (j+1) = f 0
    · obtain ⟨j, hj, eq⟩ := hit
      exact ⟨0, j+1, by omega, by omega, eq.symm⟩
    · obtain ⟨l, r, hx⟩ := List.mem_iff_append.mp (cover 0 (Nat.zero_le _))
      rw [hx, List.length_append, List.length_cons] at size
      have shorter : (l ++ r).length = n := by
        rw [List.length_append]
        omega
      have tail : ∀ j, j ≤ n → f (j+1) ∈ l ++ r := by
        intro j hj
        have mem := cover (j+1) (Nat.succ_le_succ hj)
        rw [hx, List.mem_append, List.mem_cons] at mem
        apply List.mem_append.mpr
        rcases mem with hL | eq | hR
        · exact Or.inl hL
        · exact False.elim (hit ⟨j, hj, eq⟩)
        · exact Or.inr hR
      obtain ⟨i, j, lt, le, eq⟩ := ih (fun k => f (k+1)) (l ++ r) shorter tail
      exact ⟨i+1, j+1, by omega, by omega, eq⟩

/-- A collision propagates to every later index. -/
theorem propagate {α : Type} (f : Nat → α)
    («next» : ∀ i j, f i = f j → f (i+1) = f (j+1))
    (a b : Nat) (eq : f a = f b) (k : Nat) : f (a+k) = f (b+k) := by
  induction k with
  | zero => exact eq
  | succ k ih => exact «next» (a+k) (b+k) ih

/-- The transient plus one positive period is bounded by the length
of any cover of the whole trajectory, counting duplicates. -/
theorem periodic_bounded {α : Type} (f : Nat → α)
    (xs : List α) (cover : ∀ i, f i ∈ xs)
    («next» : ∀ i j, f i = f j → f (i+1) = f (j+1)) :
    ∃ N T : Nat, 0 < T ∧ N+T ≤ xs.length ∧ ∀ i, N ≤ i → f (i+T) = f i := by
  obtain ⟨a, b, hab, hb, eq⟩ :=
    collision xs.length f xs rfl (fun i _ => cover i)
  refine ⟨a, b-a, by omega, by omega, ?_⟩
  intro i hi
  have shift := propagate f «next» a b eq (i-a)
  rw [show a+(i-a) = i by omega, show b+(i-a) = i+(b-a) by omega] at shift
  exact shift.symm

/-- A finite trajectory with consistent successors is eventually periodic. -/
theorem periodic {α : Type} (f : Nat → α)
    (finite : ∃ xs : List α, ∀ i, f i ∈ xs)
    («next» : ∀ i j, f i = f j → f (i+1) = f (j+1)) :
    ∃ N T : Nat, 0 < T ∧ ∀ i, N ≤ i → f (i+T) = f i := by
  obtain ⟨xs, cover⟩ := finite
  obtain ⟨N, T, ht, _, tail⟩ := periodic_bounded f xs cover «next»
  exact ⟨N, T, ht, tail⟩

/-- Every nonnegative multiple of a period preserves the same tail. -/
theorem multiples {α : Type} (f : Nat → α) (N T : Nat)
    (h : ∀ i, N ≤ i → f (i+T) = f i) (k i : Nat) (hi : N ≤ i) :
    f (i+T*k) = f i := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h (i+T*k) (by omega)]
    exact ih

/-- A product period synchronizes two eventually periodic trajectories.
This bound does not assert that the product is the least common period. -/
theorem common {α β : Type} (f : Nat → α) (g : Nat → β)
    (hf : ∃ N T : Nat, 0 < T ∧ ∀ i, N ≤ i → f (i+T) = f i)
    (hg : ∃ N T : Nat, 0 < T ∧ ∀ i, N ≤ i → g (i+T) = g i) :
    ∃ N T : Nat, 0 < T ∧ ∀ i, N ≤ i → f (i+T) = f i ∧ g (i+T) = g i := by
  obtain ⟨n, t, pt, ft⟩ := hf
  obtain ⟨m, s, ps, gs⟩ := hg
  refine ⟨max n m, t*s, Nat.mul_pos pt ps, ?_⟩
  intro i hi
  refine ⟨multiples f n t ft s i (by omega), ?_⟩
  rw [Nat.mul_comm t s]
  exact multiples g m s gs t i (by omega)

/-- Equality under a shift on the whole tail, without assuming a positive
shift. This lets us reason about the zero remainder in Euclidean division. -/
def From {α : Type} (f : Nat → α) (N T : Nat) : Prop :=
  ∀ i, N ≤ i → f (i+T) = f i

/-- When f has period T from N, deciding whether k is a period from
any earlier M only requires checking the indices M through N+T-1. -/
theorem finite_test {α : Type} (f : Nat → α) (N T : Nat) (pos : 0 < T)
    (h : From f N T) (M k : Nat) (hm : M ≤ N) :
    From f M k ↔ ∀ i, M ≤ i → i < N+T → f (i+k) = f i := by
  constructor
  · intro shift i hi _
    exact shift i hi
  · intro check i hi
    by_cases small : i < N
    · exact check i hi (by omega)
    let r := N + (i-N) % T
    let q := (i-N) / T
    have rn : N ≤ r := Nat.le_add_right _ _
    have ru : r < N+T := Nat.add_lt_add_left (Nat.mod_lt (i-N) pos) N
    have part : r+T*q = i := by
      dsimp [r, q]
      rw [Nat.add_assoc, Nat.mod_add_div]
      omega
    have hL := multiples f N T h q (r+k) (by omega)
    rw [show r+k+T*q = i+k by omega] at hL
    have hR := multiples f N T h q r rn
    rw [part] at hR
    exact hL.trans ((check r (Nat.le_trans hm rn) ru).trans hR.symm)

/-- A shift which succeeds on some tail already succeeds from the
beginning of any periodic tail. Advance both indices by P*B first. -/
theorem pull_back {α : Type} (f : Nat → α) (M P B t : Nat)
    (pos : 0 < P) (h : From f M P) (later : From f B t) : From f M t := by
  intro i hi
  have bound : B ≤ P*B := by
    have le := Nat.mul_le_mul_right B (show 1 ≤ P by omega)
    rw [Nat.one_mul] at le
    exact le
  have hL := multiples f M P h B (i+t) (by omega)
  rw [show i+t+P*B = i+P*B+t by omega] at hL
  have mid := later (i+P*B) (by omega)
  exact hL.symm.trans (mid.trans (multiples f M P h B i hi))

/-- Two valid shifts on the same tail give a valid remainder shift. -/
theorem mod_period {α : Type} (f : Nat → α) (M P t : Nat)
    (hp : From f M P) (ht : From f M t) : From f M (t % P) := by
  intro i hi
  have h := multiples f M P hp (t / P) (i + t % P) (by omega)
  rw [Nat.add_assoc, Nat.mod_add_div] at h
  exact h.symm.trans (ht i hi)

/-- Bounded search for the first true natural number predicate.
The supplied witness bounds the search, but not the conclusion. -/
private theorem least (p : Nat → Prop) (n : Nat) (w : ∃ i, i ≤ n ∧ p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  induction n with
  | zero =>
    obtain ⟨i, hi, pi⟩ := w
    exact ⟨i, pi, fun j _ => by omega⟩
  | succ n ih =>
    by_cases earlier : ∃ i, i ≤ n ∧ p i
    · exact ih earlier
    · obtain ⟨i, hi, pi⟩ := w
      refine ⟨i, pi, ?_⟩
      intro j pj
      have above : ¬ j ≤ n := fun le => earlier ⟨j, le, pj⟩
      omega

/-- There is a unique earliest tail and a unique least positive period
in the sense that all compatible starts and periods are exactly the
rectangle M ≤ B, P ∣ t in the following statement. -/
theorem canonical {α : Type} (f : Nat → α)
    (event : ∃ N T : Nat, 0 < T ∧ ∀ i, N ≤ i → f (i+T) = f i) :
    ∃ M P : Nat, 0 < P ∧ ∀ B t : Nat, 0 < t → (From f B t ↔ M ≤ B ∧ P ∣ t) := by
  obtain ⟨N, T, pos, h⟩ := event
  obtain ⟨M, ⟨A, pa, ha⟩, minM⟩ :=
    least (fun n => ∃ a, 0 < a ∧ From f n a) N ⟨N, Nat.le_refl _, T, pos, h⟩
  obtain ⟨P, ⟨pp, hp⟩, minP⟩ :=
    least (fun a => 0 < a ∧ From f M a) A ⟨A, Nat.le_refl _, pa, ha⟩
  refine ⟨M, P, pp, ?_⟩
  intro B t pt
  constructor
  · intro ht
    refine ⟨minM B ⟨t, pt, ht⟩, ?_⟩
    have ht' := pull_back f M P B t pp hp ht
    have rem := mod_period f M P t hp ht'
    have rz : t % P = 0 := by
      by_cases pr : 0 < t % P
      · have lo := minP (t % P) ⟨pr, rem⟩
        have ub := Nat.mod_lt t pp
        omega
      · omega
    have eq := Nat.mod_add_div t P
    rw [rz, Nat.zero_add] at eq
    exact ⟨t / P, eq.symm⟩
  · rintro ⟨mb, k, hk⟩ i hi
    rw [hk]
    exact multiples f M P hp k i (Nat.le_trans mb hi)

/-- A shift on the domain of odd heights only. -/
def OddFrom {α : Type} (f : Nat → α) (M T : Nat) : Prop :=
  ∀ m, M ≤ m → m % 2 = 1 → f (m+T) = f m

/-- Convert an even height increment into an increment of the sequence
counting odd heights from 3. -/
theorem odd_iff {α : Type} (f : Nat → α) (B t : Nat) :
    OddFrom f (2*B+3) (2*t) ↔ From (fun i => f (2*i+3)) B t := by
  constructor
  · intro h i hi
    have e := h (2*i+3) (by omega) (by omega)
    rw [show 2*i+3+2*t = 2*(i+t)+3 by omega] at e
    exact e
  · intro h m hm odd
    let i := (m-3)/2
    have repr : m = 2*i+3 := by dsimp [i]; omega
    have e : f (2*(i+t)+3) = f (2*i+3) := h i (by omega)
    rw [show 2*(i+t)+3 = m+2*t by omega, ← repr] at e
    exact e

private theorem double_dvd (a b : Nat) : 2*a ∣ 2*b ↔ a ∣ b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [Nat.mul_assoc] at hk
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [Nat.mul_assoc, hk]⟩

/-- The earliest starting height and the least positive height shift
exist simultaneously. A step of the odd subsequence equals two rows. -/
theorem canonical_odd {α : Type} (f : Nat → α)
    (event : ∃ N T : Nat, 0 < T ∧
      ∀ i, N ≤ i → f (2*(i+T)+3) = f (2*i+3)) :
    ∃ M P : Nat, 3 ≤ M ∧ M % 2 = 1 ∧ 0 < P ∧ P % 2 = 0 ∧
      ∀ B t : Nat, 3 ≤ B → B % 2 = 1 → 0 < t → t % 2 = 0 →
        (OddFrom f B t ↔ M ≤ B ∧ P ∣ t) := by
  obtain ⟨n, p, hp, tail⟩ := canonical (fun i => f (2*i+3)) event
  refine ⟨2*n+3, 2*p, by omega, by omega, by omega, by omega, ?_⟩
  intro B t hb bob ht tev
  let j := (B-3)/2
  let q := t/2
  have eB : B = 2*j+3 := by dsimp [j]; omega
  have et : t = 2*q := by dsimp [q]; omega
  have pq : 0 < q := by omega
  rw [eB, et, odd_iff, tail j q pq, double_dvd]
  exact and_congr (by omega) Iff.rfl

/-- An odd multiple is even only if its other factor is even.
We state the cancellation in a form which also supplies the quotient. -/
private theorem halve (t x y : Int) (h : (18*t+11)*x = 2*y) :
    ∃ u : Int, (18*t+11)*u = y := by
  have he : 2 ∣ x := by
    rw [Int.add_mul, Int.mul_assoc] at h
    omega
  obtain ⟨u, hu⟩ := he
  refine ⟨u, ?_⟩
  rw [hu, Int.mul_left_comm (18*t+11) 2 u] at h
  omega

/-- For width 6t+5, an integral gain z over a positive even shift T
must have a shift divisible by 2(18t+11). The argument works for
signed variables as well. It uses 9(14t+9) - 7(18t+11) = 4. -/
theorem width_dvd (t T z : Int) (h : (18*t+11)*z = (14*t+9)*T)
    (ev : 2 ∣ T) : 2*(18*t+11) ∣ T := by
  have h4 : (18*t+11)*(9*z - 7*T) = 2*(2*T) := by
    rw [Int.mul_sub, Int.mul_left_comm (18*t+11) 9 z, h,
        Int.mul_left_comm (18*t+11) 7 T]
    simp only [Int.add_mul, Int.mul_assoc]
    omega
  obtain ⟨v, hv⟩ := halve t (9*z-7*T) (2*T) h4
  obtain ⟨w, hw⟩ := halve t v T hv
  obtain ⟨q, hq⟩ := ev
  obtain ⟨r, hr⟩ := halve t w q (hw.trans hq)
  refine ⟨r, ?_⟩
  rw [Int.mul_assoc, hr]
  exact hq

/-- At width n = 6t+5 the slope is (14t+9)/(18t+11).
Multiplication by its positive denominator avoids rational arithmetic. -/
def widthError (t : Nat) (gap : Nat → Int) (m : Nat) : Int :=
  (18*(t : Int)+11)*gap m - (14*(t : Int)+9)*m

/-- Deduce the necessary divisibility directly from the periodicity
of the scaled remainder. The witness z is the actual integral gain
between two allowed heights, even when the start B is even. -/
theorem gap_period_dvd (t : Nat) (gap : Nat → Int) (B T : Nat)
    (ev : T % 2 = 0) (period : OddFrom (widthError t gap) B T) :
    2*(18*(t : Int)+11) ∣ (T : Int) := by
  let j := 2*B+3
  have hj : B ≤ j := by dsimp [j]; omega
  have odd : j % 2 = 1 := by dsimp [j]; omega
  have step := period j hj odd
  unfold widthError at step
  rw [Int.natCast_add j T, Int.mul_add (14*(t : Int)+9) (j : Int) (T : Int)] at step
  apply width_dvd (t : Int) (T : Int) (gap (j+T)-gap j)
  · rw [Int.mul_sub]
    omega
  · omega

/-- Even allowing a separate starting point at each width, no single
positive even height shift can work for all widths 6t+5. The choice
t = T makes the necessary divisor strictly greater than the shift. -/
theorem no_common_gap_period (gaps : Nat → Nat → Int) (T : Nat)
    (pos : 0 < T) (ev : T % 2 = 0)
    (all : ∀ t : Nat, ∃ B, OddFrom (widthError t (gaps t)) B T) : False := by
  obtain ⟨B, period⟩ := all T
  have dvd := gap_period_dvd T (gaps T) B T ev period
  have le := Int.le_of_dvd (show 0 < (T : Int) by omega) dvd
  omega

end Strip.Cycles
