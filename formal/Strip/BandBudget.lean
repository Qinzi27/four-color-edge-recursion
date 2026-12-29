import Strip.RowWindow
import Strip.CornerSum

/-!
# Clean intervals in a row budget

The interval [a,a+n) has d positive rows and d+1 intervening gaps,
including its two ends and all empty gaps. A gap of length at most two
can serve at most two rows of unit cost. The induction keeps one of its
two incidences available when it is the initial gap of a suffix.
The proof uses only the row charges of an actual layout.
-/

namespace Strip.BandBudget

open Grid Prune Cells RowLedger RowWindow Incidence

set_option maxHeartbeats 1200000

variable {f : Nat → Nat} {a n m L : Nat}

def tally (f : Nat → Nat) (a n : Nat) : Nat :=
  ((List.range n).map fun i => f (a+i)).sum

def clean (f : Nat → Nat) (a n : Nat) : Prop :=
  ∀ i, i < n → f (a+i) = 0

def hasRun (f : Nat → Nat) (a n L : Nat) : Prop :=
  ∃ y, a ≤ y ∧ y+L ≤ a+n ∧ clean f y L

theorem head (f : Nat → Nat) (a n : Nat) :
    tally f a (n+1) = f a + tally f (a+1) n := by
  unfold tally
  rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
  simp only [Function.comp_def,Nat.add_zero,Nat.succ_eq_add_one,Nat.add_assoc,
    Nat.add_comm 1]

theorem split (h : clean f a n) (r : Nat) :
    tally f a (n+1+r) = f (a+n) + tally f (a+n+1) r := by
  induction n generalizing a with
  | zero =>
    rw [Nat.zero_add,Nat.add_comm 1,head]
    rfl
  | succ n ih =>
    have tail : clean f (a+1) n := by
      intro i lt
      rw [show a+1+i = a+(i+1) by omega]
      exact h _ (by omega)
    have zero : f a = 0 := h 0 (by omega)
    rw [show n.succ+1+r = n+1+r+1 by omega,head,zero,Nat.zero_add,ih tail,
      show a+1+n = a+n.succ by omega]

theorem first (f : Nat → Nat) (a n : Nat) :
    clean f a n ∨ ∃ j, j < n ∧ 0 < f (a+j) ∧ clean f a j := by
  induction n with
  | zero => exact .inl (fun i hi => by omega)
  | succ n ih =>
    rcases ih with h | ⟨j,lt,pos,ok⟩
    · by_cases z : f (a+n) = 0
      · left
        intro i hi
        by_cases eq : i = n
        · rwa [eq]
        · exact h i (by omega)
      · exact .inr ⟨n,by omega,by omega,h⟩
    · exact .inr ⟨j,by omega,pos,ok⟩

/-- The initial gap of length j consumes one incidence if j ≤ 2. -/
def short (j : Nat) : Nat := if j ≤ 2 then 1 else 0

private theorem space (h : 3 ≤ L) (lt : n < L) :
    n + (L-3) * short n ≤ L-1 := by
  unfold short
  split <;> simp <;> omega

private theorem flank (safe : IsolatedFree m f) (stop : a+n+1+3 ≤ m)
    (left : clean f a n) (long : 3 ≤ n) (right : clean f (a+n+1) 3) :
    f (a+n) ≠ 1 := by
  have up (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 3) : f (a+n-i) = 0 := by
    rw [show a+n-i = a+(n-i) by omega]
    exact left _ (by omega)
  have down (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 3) : f (a+n+i) = 0 := by
    rw [show a+n+i = a+n+1+(i-1) by omega]
    exact right _ (by omega)
  exact safe _ (by omega) (by omega) (up 1 (by decide) (by decide))
    (up 2 (by decide) (by decide)) (up 3 (by decide) (by decide))
    (down 1 (by decide) (by decide)) (down 2 (by decide) (by decide))
    (down 3 (by decide) (by decide))

private theorem initial {j : Nat} (run : clean f a j) (lt : j ≤ n)
    (e : short j = 0) : 3 ≤ n ∧ clean f a 3 := by
  unfold short at e
  split at e
  · omega
  · exact ⟨by omega,fun i hi => run i (by omega)⟩

/-- Here d counts positive rows, q counts unit rows, z counts short
gaps and e records whether the initial gap is short. Even the empty
interval has one gap, so it starts with z = e = 1. -/
theorem count (safe : IsolatedFree m f) (stop : a+n ≤ m)
    (len : 3 ≤ L) (no : ¬hasRun f a n L) :
    ∃ d q z e : Nat, d ≤ tally f a n ∧ q ≤ d ∧ 2*d ≤ tally f a n + q ∧
      e ≤ 1 ∧ (e = 0 → 3 ≤ n ∧ clean f a 3) ∧ q+e ≤ 2*z ∧
      n + (L-3)*z ≤ d + (L-1)*(d+1) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    have small (j : Nat) (lt : j ≤ n) (ok : clean f a j) : j < L := by
      apply Classical.byContradiction
      intro big
      exact no ⟨a,by omega,by omega,fun i hi => ok _ (by omega)⟩
    rcases first f a n with ok | ⟨j,lt,pos,ok⟩
    · have w := space len (small n (by omega) ok)
      refine ⟨0,0,short n,short n,by omega,by omega,by omega,?_,
        initial ok (by omega),by omega,?_⟩
      · unfold short; split <;> omega
      · simpa using w
    let r := n-j-1
    have nr : n = j+1+r := by unfold r; omega
    have rest : ¬hasRun f (a+j+1) r L := by
      rintro ⟨y,hy,top,run⟩
      exact no ⟨y,by omega,by omega,run⟩
    obtain ⟨d,q,z,e,cost,sub,pay,cap,front,hits,size⟩ :=
      ih r (by omega) (a := a+j+1) (by omega) rest
    let u := if f (a+j) = 1 then 1 else 0
    have rate : u ≤ 1 ∧ 2 ≤ f (a+j) + u := by unfold u; split <;> omega
    have touch : u ≤ short j + e := by
      by_cases side : short j + e = 0
      · obtain ⟨long,run⟩ := front (by omega)
        have right := flank safe (by omega) ok (initial ok (Nat.le_refl _) (by omega)).1 run
        simp [u,right]
      · omega
    have charge : tally f a n = f (a+j) + tally f (a+j+1) r := by
      rw [nr,split ok]
    have gap := space len (small j (by omega) ok)
    have b : short j ≤ 1 := by unfold short; split <;> omega
    refine ⟨d+1,q+u,z+short j,short j,by omega,by omega,by omega,b,
      initial ok (by omega),by omega,?_⟩
    rw [Nat.mul_add (L-3),Nat.mul_add (L-1) (d+1),Nat.mul_one]
    omega

/-- A budget B allows at most B positive rows. The excess of their
number over the short gaps is at most floor(B/2). -/
theorem lengthBound {B : Nat} (safe : IsolatedFree m f) (stop : a+n ≤ m)
    (budget : tally f a n ≤ B) (len : 3 ≤ L) (no : ¬hasRun f a n L) :
    n ≤ 3*B + (L-3)*(B/2) + (L-1) := by
  obtain ⟨d,q,z,e,cost,_,pay,_,_,hits,size⟩ := count safe stop len no
  have dz : d ≤ z + B/2 := by omega
  have mul := Nat.mul_le_mul_left (L-3) dz
  rw [Nat.mul_add] at mul
  rw [Nat.mul_add,Nat.mul_one,show L-1 = L-3+2 by omega,
    Nat.add_mul] at size
  omega

/-- Once eight rows are set aside at either end, a budget of 17
forces a run of length L whenever the whole height exceeds 9L+42. -/
theorem run (safe : IsolatedFree m f) (budget : tally f 8 (m-16) ≤ 17)
    (len : 3 ≤ L) (high : 9*L+42 < m) :
    ∃ y, 8 ≤ y ∧ y+L+8 ≤ m ∧ ∀ i, i < L → f (y+i) = 0 := by
  have yes : hasRun f 8 (m-16) L := by
    apply Classical.byContradiction
    intro no
    have h := lengthBound safe (by omega) budget len no
    omega
  obtain ⟨y,lo,hi,ok⟩ := yes
  exact ⟨y,lo,by omega,ok⟩

theorem run8 (safe : IsolatedFree m f) (budget : tally f 8 (m-16) ≤ 17)
    (high : 114 < m) :
    ∃ y, 8 ≤ y ∧ y+8+8 ≤ m ∧ ∀ i, i < 8 → f (y+i) = 0 :=
  run safe budget (by decide) high

theorem run17 (safe : IsolatedFree m f) (budget : tally f 8 (m-16) ≤ 17)
    (high : 195 < m) :
    ∃ y, 8 ≤ y ∧ y+17+8 ≤ m ∧ ∀ i, i < 17 → f (y+i) = 0 :=
  run safe budget (by decide) high

variable {w : List (Pins 18)} {T P F : List (Cell 18)}

/-- All hypotheses are read from actual layouts. No decomposition,
edit operation or additional geometric premise is required. -/
theorem actual (lay : Layout w T P F) (above : 12*w.length < countWord w + 10)
    (len : 3 ≤ L) (high : 9*L+42 < w.length) :
    ∃ y, 8 ≤ y ∧ y+L+8 ≤ w.length ∧ ∀ i, i < L → row w T (y+i) = 0 :=
  run (noOne18 lay (by omega)) (CornerSum.cap lay (by omega) above) len high

theorem actual8 (lay : Layout w T P F) (above : 12*w.length < countWord w + 10)
    (high : 114 < w.length) :
    ∃ y, 8 ≤ y ∧ y+8+8 ≤ w.length ∧ ∀ i, i < 8 → row w T (y+i) = 0 :=
  actual lay above (by decide) high

theorem actual17 (lay : Layout w T P F) (above : 12*w.length < countWord w + 10)
    (high : 195 < w.length) :
    ∃ y, 8 ≤ y ∧ y+17+8 ≤ w.length ∧ ∀ i, i < 17 → row w T (y+i) = 0 :=
  actual lay above (by decide) high

theorem violation (h : (rect 18 3).minimal w)
    (above : 12*w.length < countWord w + 10) (len : 3 ≤ L)
    (high : 9*L+42 < w.length) :
    ∃ T P F, Layout w T P F ∧ ∃ y, 8 ≤ y ∧ y+L+8 ≤ w.length ∧
      ∀ i, i < L → row w T (y+i) = 0 := by
  obtain ⟨T,P,F,lay,_⟩ := heavy18 h (by omega) above
  exact ⟨T,P,F,lay, actual lay above len high⟩

end Strip.BandBudget
