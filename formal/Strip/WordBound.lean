import Std

/-!
# A potential for the paid rows at width eighteen

Work backwards. A state (w,p) records an actual prefix w of the interval
already read and credit p. For a new fee c, either we exhibit a forbidden
prefix or we can move to a prefix of c :: w with credit p' satisfying
s + p' ≤ p + t*c. Thus the length n obeys s*n ≤ t*sum + initial_credit.
Only the explicit transition inequalities need to be checked.
-/
namespace Strip.WordBound

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev State := List Nat × Nat

def patterns : List (List Nat) := [
  [0,0,0,1,0,0,0],
  [0,0,0,0,2,0,0,0,0],
  [0,0,0,0,1,1,0,0,0,0],
  [0,0,0,0,1,0,1,0,0],
  [0,0,0,1,0,0,1,0],
  [0,0,0,1,0,1,1,0,0,0],
  [0,0,0,1,0,0,1,1,0,0],
  [0,0,1,0,1,0,1,0,0,0],
  [0,0,0,1,0,0,2,0,0],
  [0,0,0,1,0,1,0,1,0,1,0,0],
  [0,0,0,1,0,0,1,1,0,1,0,0],
  [0,0,0,0,1,1,0,0,0,1,1]]

def blocked (L : Nat) : List (List Nat) :=
  List.replicate L 0 :: (patterns ++ patterns.map List.reverse)

def ok (L s t : Nat) (states : List State) (u : State) (c : Nat) : Bool :=
  ((blocked L).any fun w => w.isPrefixOf (c :: u.1)) ||
    (states.any fun v => v.1.isPrefixOf (c :: u.1) && decide (s + v.2 ≤ u.2 + t*c))

def check (L s t : Nat) (states : List State) : Bool :=
  states.all fun u => (ok L s t states u 0 && ok L s t states u 1 && ok L s t states u 2)

/-- Exclude a local word from all intervals that miss both end rows. -/
def Forbidden (m : Nat) (f : Nat → Nat) (word : List Nat) : Prop :=
  ∀ i : Nat, 1 ≤ i → i + word.length < m →
    (List.range word.length).map (fun j => f (i+j)) ≠ word

-- Explicit certificates. The only privileged entry is the initial ([],p).
def table8 : List State := [
  ([], 14),
  ([0], 12),
  ([0,0], 10),
  ([0,0,0], 8),
  ([0,0,0,0], 6),
  ([1,0,0,0], 9),
  ([0,0,0,0,0], 4),
  ([0,1,0,0,0], 5),
  ([1,0,0,0,0], 5),
  ([1,0,0,1,0], 9),
  ([1,0,1,0,0], 10),
  ([2,0,0,0,0], 11),
  ([0,0,0,0,0,0], 2),
  ([0,0,1,0,0,0], 1),
  ([0,1,0,0,0,0], 3),
  ([0,1,0,0,1,0], 6),
  ([0,1,0,1,0,0], 8),
  ([0,2,0,0,0,0], 9),
  ([1,0,0,2,0,0], 9),
  ([1,1,0,0,0,0], 10),
  ([0,0,0,0,0,0,0], 0),
  ([0,0,1,0,0,1,0], 4),
  ([0,0,1,0,1,0,0], 6),
  ([0,0,2,0,0,0,0], 6),
  ([0,1,0,0,2,0,0], 6),
  ([0,1,1,0,0,0,0], 8),
  ([1,0,0,1,0,0,0], 6),
  ([1,0,0,1,1,0,0], 9),
  ([1,0,1,0,0,0,0], 8),
  ([1,0,1,0,1,0,0], 11),
  ([1,0,1,1,0,0,0], 11),
  ([1,1,0,1,0,0,0], 13),
  ([2,0,0,1,0,0,0], 11),
  ([0,0,0,1,0,1,0,0], 4),
  ([0,0,0,2,0,0,0,0], 4),
  ([0,0,1,0,0,2,0,0], 4),
  ([0,0,1,1,0,0,0,0], 6),
  ([0,1,0,0,1,1,0,0], 6),
  ([0,1,0,1,0,0,0,0], 6),
  ([0,1,0,1,0,1,0,0], 9),
  ([0,1,0,1,1,0,0,0], 9),
  ([0,1,1,0,1,0,0,0], 11),
  ([0,2,0,0,1,0,0,0], 9),
  ([1,1,0,0,1,0,0,0], 11),
  ([0,0,0,1,1,0,0,0,0], 4),
  ([0,0,1,0,0,1,1,0,0], 4),
  ([0,0,1,0,1,0,1,0,0], 4),
  ([0,0,1,0,1,1,0,0,0], 4),
  ([0,0,1,1,0,1,0,0,0], 9),
  ([0,1,1,0,0,1,0,0,0], 9)]

def table17 : List State := [
  ([], 48),
  ([0], 45),
  ([0,0], 42),
  ([0,0,0], 39),
  ([0,0,0,0], 36),
  ([1,0,0,0], 32),
  ([0,0,0,0,0], 33),
  ([0,1,0,0,0], 13),
  ([1,0,0,0,0], 16),
  ([1,0,0,1,0], 32),
  ([1,0,1,0,0], 32),
  ([2,0,0,0,0], 35),
  ([0,0,0,0,0,0], 30),
  ([0,0,1,0,0,0], 3),
  ([0,1,0,0,1,0], 19),
  ([0,1,0,1,0,0], 22),
  ([0,2,0,0,0,0], 32),
  ([1,0,0,2,0,0], 32),
  ([1,0,1,0,0,0], 25),
  ([1,1,0,0,0,0], 32),
  ([0,0,0,0,0,0,0], 27),
  ([0,0,1,0,0,1,0], 16),
  ([0,0,1,0,1,0,0], 19),
  ([0,0,2,0,0,0,0], 19),
  ([0,1,0,0,2,0,0], 19),
  ([0,1,1,0,0,0,0], 22),
  ([1,0,0,1,0,0,0], 19),
  ([1,0,0,1,1,0,0], 32),
  ([1,0,1,0,1,0,0], 35),
  ([1,0,1,1,0,0,0], 35),
  ([1,1,0,1,0,0,0], 38),
  ([2,0,0,1,0,0,0], 35),
  ([0,0,0,0,0,0,0,0], 24),
  ([0,0,0,1,0,1,0,0], 16),
  ([0,0,0,2,0,0,0,0], 16),
  ([0,0,1,0,0,2,0,0], 16),
  ([0,0,1,1,0,0,0,0], 19),
  ([0,1,0,0,1,1,0,0], 19),
  ([0,1,0,1,0,1,0,0], 32),
  ([0,1,0,1,1,0,0,0], 32),
  ([0,1,1,0,1,0,0,0], 35),
  ([0,2,0,0,1,0,0,0], 32),
  ([1,1,0,0,1,0,0,0], 35),
  ([0,0,0,0,0,0,0,0,0], 21),
  ([0,0,0,1,1,0,0,0,0], 16),
  ([0,0,1,0,0,1,1,0,0], 16),
  ([0,0,1,0,1,0,1,0,0], 16),
  ([0,0,1,0,1,1,0,0,0], 16),
  ([0,0,1,1,0,1,0,0,0], 32),
  ([0,1,1,0,0,1,0,0,0], 32),
  ([0,0,0,0,0,0,0,0,0,0], 18),
  ([0,0,0,0,0,0,0,0,0,0,0], 15),
  ([0,0,0,0,0,0,0,0,0,0,0,0], 12),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0], 9),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0], 6),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], 3),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], 0)]

/-- A higher credit per row, using the three additional words of cost four. -/
def sharp8 : List State := [
  ([], 21),
  ([0], 18),
  ([1], 21),
  ([0,0], 15),
  ([1,0], 21),
  ([1,1], 21),
  ([0,0,0], 12),
  ([0,1,0], 18),
  ([0,1,1], 18),
  ([1,0,0], 21),
  ([2,0,0], 21),
  ([0,0,0,0], 9),
  ([0,0,1,0], 15),
  ([0,0,1,1], 15),
  ([0,1,0,0], 18),
  ([0,2,0,0], 18),
  ([1,0,0,0], 14),
  ([1,1,0,0], 21),
  ([0,0,0,0,0], 6),
  ([0,0,0,1,1], 12),
  ([0,0,2,0,0], 15),
  ([0,1,0,0,0], 9),
  ([0,1,1,0,0], 18),
  ([1,0,0,0,0], 7),
  ([1,0,0,1,0], 14),
  ([1,0,1,0,0], 16),
  ([1,1,0,0,0], 21),
  ([2,0,0,0,0], 17),
  ([0,0,0,0,0,0], 3),
  ([0,0,1,0,0,0], 0),
  ([0,0,1,1,0,0], 15),
  ([0,1,0,0,0,0], 4),
  ([0,1,0,0,1,0], 10),
  ([0,1,0,1,0,0], 13),
  ([0,1,1,0,0,0], 18),
  ([0,2,0,0,0,0], 14),
  ([1,0,0,0,1,1], 12),
  ([1,0,0,2,0,0], 14),
  ([1,0,1,0,0,0], 16),
  ([1,1,0,0,0,0], 14),
  ([1,1,0,1,0,0], 21),
  ([0,0,0,0,0,0,0], 0),
  ([0,0,1,0,0,1,0], 7),
  ([0,0,1,0,1,0,0], 10),
  ([0,0,2,0,0,0,0], 10),
  ([0,1,0,0,2,0,0], 10),
  ([0,1,0,1,0,0,0], 13),
  ([0,1,1,0,0,0,0], 11),
  ([0,1,1,0,1,0,0], 18),
  ([1,0,0,1,0,0,0], 7),
  ([1,0,0,1,1,0,0], 14),
  ([1,0,1,0,0,0,0], 10),
  ([1,0,1,0,1,0,0], 14),
  ([1,0,1,1,0,0,0], 17),
  ([1,1,0,0,0,1,1], 14),
  ([1,1,0,1,0,0,0], 17),
  ([2,0,0,1,0,0,0], 17),
  ([0,0,0,1,0,1,0,0], 7),
  ([0,0,0,2,0,0,0,0], 7),
  ([0,0,1,0,0,2,0,0], 7),
  ([0,0,1,1,0,0,0,0], 8),
  ([0,0,1,1,0,1,0,0], 15),
  ([0,1,0,0,1,1,0,0], 10),
  ([0,1,0,1,0,0,0,0], 7),
  ([0,1,0,1,0,1,0,0], 10),
  ([0,1,0,1,1,0,0,0], 14),
  ([0,1,1,0,0,0,1,1], 11),
  ([0,1,1,0,1,0,0,0], 14),
  ([0,2,0,0,1,0,0,0], 14),
  ([1,0,1,0,1,0,0,0], 14),
  ([1,1,0,0,1,0,0,0], 14),
  ([0,0,0,1,1,0,0,0,0], 5),
  ([0,0,1,0,0,1,1,0,0], 7),
  ([0,0,1,0,1,0,1,0,0], 7),
  ([0,0,1,0,1,1,0,0,0], 7),
  ([0,0,1,1,0,0,0,1,1], 8),
  ([0,0,1,1,0,1,0,0,0], 7),
  ([0,1,0,1,0,1,0,0,0], 10),
  ([0,1,1,0,0,1,0,0,0], 10),
  ([1,0,0,1,1,0,1,0,0], 14),
  ([1,0,1,0,1,0,1,0,0], 17),
  ([0,0,0,1,1,0,0,0,1,1], 5),
  ([0,1,0,0,1,1,0,1,0,0], 10),
  ([0,1,0,1,0,1,0,1,0,0], 14),
  ([1,0,0,0,1,1,0,0,0,0], 12),
  ([1,0,1,0,1,0,1,0,0,0], 17),
  ([1,0,1,1,0,0,1,0,0,0], 17),
  ([0,0,1,0,0,1,1,0,1,0,0], 7),
  ([0,0,1,0,1,0,1,0,1,0,0], 7),
  ([0,1,0,1,0,1,0,1,0,0,0], 14),
  ([0,1,0,1,1,0,0,1,0,0,0], 14)]

theorem okSharp : check 8 3 10 sharp8 = true := by decide +kernel
theorem ok8 : check 8 2 7 table8 = true := by decide +kernel
theorem ok17 : check 17 3 19 table17 = true := by decide +kernel

variable {s t L p m a b n : Nat} {f : Nat → Nat} {states : List State}

private theorem transition (valid : check L s t states = true)
    (start : ([],p) ∈ states) (reset : s+p ≤ t*3) (c : Nat)
    {u : State} (hu : u ∈ states) (clear : ∀ w ∈ blocked L, ¬ w <+: (c :: u.1)) :
    ∃ v ∈ states, v.1 <+: (c :: u.1) ∧ s + v.2 ≤ u.2 + t*c := by
  by_cases ge : 3 ≤ c
  · have h := Nat.mul_le_mul_left t ge
    exact ⟨([],p),start,List.nil_prefix,by change s+p ≤ u.2 + t*c; omega⟩
  have test := List.all_eq_true.mp valid u hu
  simp only [Bool.and_eq_true] at test
  have pass : ok L s t states u c = true := by
    rcases show c = 0 ∨ c = 1 ∨ c = 2 by omega with rfl | rfl | rfl
    · exact test.1.1
    · exact test.1.2
    · exact test.2
  unfold ok at pass
  simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    List.isPrefixOf_iff_prefix,decide_eq_true_eq] at pass
  rcases pass with ⟨w,hw,hit⟩ | step
  · exact False.elim (clear w hw hit)
  · exact step

/-- Row costs on the half-open interval [a,a+n). -/
def fees (f : Nat → Nat) (a n : Nat) : List Nat :=
  (List.range n).map fun i => f (a+i)

private theorem uncons : fees f a (n+1) = f a :: fees f (a+1) n := by
  unfold fees
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp_def,Nat.add_zero,Nat.succ_eq_add_one,Nat.add_assoc,
    Nat.add_comm 1]

private theorem exactPrefix {w : List Nat} (h : w <+: fees f a n) :
    fees f a w.length = w := by
  apply List.ext_getElem (by simp [fees])
  intro i _ lt
  rw [h.getElem lt]
  simp only [fees,List.getElem_map,List.getElem_range]

private theorem scan (valid : check L s t states = true)
    (start : ([],p) ∈ states) (reset : s+p ≤ t*3)
    (clear : ∀ y, a ≤ y → ∀ w ∈ blocked L, y + w.length ≤ a+n → fees f y w.length ≠ w) :
    ∃ u ∈ states, u.1 <+: fees f a n ∧ s*n + u.2 ≤ t*(fees f a n).sum + p := by
  induction n generalizing a with
  | zero => exact ⟨([],p),start,List.nil_prefix,by simp [fees]⟩
  | succ n ih =>
    obtain ⟨u,hu,hpre,bound⟩ := ih (a := a+1) (by
      intro y hy w hw fit
      exact clear y (by omega) w hw (by omega))
    have extend : f a :: u.1 <+: fees f a (n+1) := by
      obtain ⟨tail,eq⟩ := hpre
      exact ⟨tail, by rw [List.cons_append,eq,uncons]⟩
    obtain ⟨v,hv,pre,step⟩ := transition valid start reset (f a) hu (by
      intro w hw hit
      have h := hit.trans extend
      have le := h.length_le
      simp only [fees,List.length_map,List.length_range] at le
      exact clear a (by omega) w hw (by omega) (exactPrefix h))
    refine ⟨v,hv,pre.trans extend,?_⟩
    rw [uncons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
    omega

theorem lengthBound (valid : check L s t states = true)
    (start : ([],p) ∈ states) (reset : s+p ≤ t*3)
    (safe : ∀ w ∈ patterns, Forbidden m f w ∧ Forbidden m f w.reverse)
    (lo : 1 ≤ a) (hi : 1 ≤ b) (fit : a+b ≤ m)
    (no : ¬ ∃ y, a ≤ y ∧ y+L+b ≤ m ∧ ∀ i, i < L → f (y+i) = 0) :
    s*(m-a-b) ≤ t*(fees f a (m-a-b)).sum + p := by
  suffices clear : ∀ y, a ≤ y → ∀ w ∈ blocked L, y + w.length ≤ a+(m-a-b) →
      fees f y w.length ≠ w by
    obtain ⟨_,_,_,bound⟩ := scan valid start reset clear
    omega
  intro y hy w hw endAt
  simp only [blocked,List.mem_cons,List.mem_append,List.mem_map] at hw
  rcases hw with rfl | mem | ⟨v,mem,rfl⟩
  · intro eq
    rw [List.length_replicate] at endAt eq
    apply no
    refine ⟨y,hy,by omega,?_⟩
    intro i lt
    have h := congrArg (fun u : List Nat => u[i]?) eq
    simpa [fees,List.getElem?_eq_getElem,lt] using h
  · exact (safe w mem).1 y (by omega) (by omega)
  · exact (safe v mem).2 y (by omega) (by omega)

/-- If at most 17 units remain, counting one extra unit for each
eight-row end, there is a clean interval of the required length. -/
theorem run (safe : ∀ w ∈ patterns, Forbidden m f w ∧ Forbidden m f w.reverse)
    (len : L = 8 ∨ L = 17)
    (long : (L = 8 → 75 < m) ∧ (L = 17 → 127 < m))
    (lo : a = 1 ∨ a = 8) (hi : b = 1 ∨ b = 8) (fit : a+b ≤ m)
    (budget : ((List.range (m-a-b)).map fun i => f (a+i)).sum + a/8 + b/8 ≤ 17) :
    ∃ y, a ≤ y ∧ y+L+b ≤ m ∧ ∀ i, i < L → f (y+i) = 0 := by
  change (fees f a (m-a-b)).sum + a/8 + b/8 ≤ 17 at budget
  apply Classical.byContradiction
  intro no
  rcases len with rfl | rfl
  · have bound := lengthBound ok8 (p := 14) (by decide) (by decide) safe
      (by omega) (by omega) fit no
    have := long.1 rfl
    omega
  · have bound := lengthBound ok17 (p := 48) (by decide) (by decide) safe
      (by omega) (by omega) fit no
    have := long.2 rfl
    omega

end Strip.WordBound
