import Strip.Pump

/-!
# Summing the two half payments

Subtract the guaranteed two units in each internal group. A row of
remaining cost zero must recover two halves from its neighbours, unless
one of the three rows is standard. A row with d remaining units can
supply d-1 halves to each of its two neighbours after retaining one unit.
Each standard row can excuse at most three requests.
-/
namespace Strip.PackSum

def total (f : Nat → Nat) (a n : Nat) := ((List.range' a n).map f).sum

variable {f d s : Nat → Nat} {a n : Nat}

theorem split (f : Nat → Nat) (a n k : Nat) :
    total f a (n+k) = total f a n + total f (a+n) k := by
  unfold total
  rw [← List.range'_append,Nat.one_mul]
  exact Pump.weight_append _ _ _

theorem last (f : Nat → Nat) (a n : Nat) :
    total f a (n+1) = total f a n + f (a+n) := by
  rw [split]
  simp [total,List.range']

theorem front (f : Nat → Nat) (a n : Nat) :
    total f a (n+1) = f a + total f (a+1) n := by
  simp [total,List.range']

theorem part (f : Nat → Nat) {b k : Nat} (lo : a ≤ b) (hi : b+k ≤ a+n) :
    total f b k ≤ total f a n := by
  rw [show n = (b-a) + (k + (a+n-(b+k))) by omega,split f a,
    show a+(b-a) = b by omega,split f b]
  omega

theorem less (f : Nat → Nat) (ok : ∀ i, a ≤ i → i < a+n → 2 ≤ f i) :
    total (fun i => f i-2) a n + 2*n = total f a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,last f]
    have prev := ih (fun i low high => ok i low (by omega))
    have final := ok (a+n) (by omega) (by omega)
    omega

def offer (d : Nat → Nat) (i : Nat) := d i - 1

def good (d s : Nat → Nat) (i : Nat) : Prop :=
  2 + 2*offer d (i+1) ≤ 2*d (i+1) + offer d i + offer d (i+2) +
    2*(s i + s (i+1) + s (i+2))

private theorem sum (h : ∀ i, a ≤ i → i < a+n → good d s i) :
    2*n + offer d (a+1) + offer d (a+n) ≤
      2*total d (a+1) n + offer d a + offer d (a+n+1) +
      2*(total s a n + total s (a+1) n + total s (a+2) n) := by
  induction n with
  | zero => simp [total,Nat.add_comm]
  | succ n ih =>
    have old := ih (fun i l g => h i l (by omega))
    have next := h (a+n) (by omega) (by omega)
    unfold good at next
    rw [last d,last s,last s (a+1),last s (a+2)]
    rw [show a+1+n = a+n+1 by omega,show a+2+n = a+n+2 by omega,
      show a+(n+1) = a+n+1 by omega,show a+n+1+1 = a+n+2 by omega]
    omega

theorem bound (h : ∀ i, a ≤ i → i+2 < a+n → good d s i) :
    n ≤ total d a n + 2 + 3*total s a n := by
  by_cases small : n < 2
  · omega
  let k := n-2
  have eq : n = k+1+1 := by omega
  have pay := sum (a := a) (n := k) (d := d) (s := s)
    (fun i l g => h i l (by omega))
  have l := part s (a := a) (n := n) (b := a) (k := k) (by omega) (by omega)
  have m := part s (a := a) (n := n) (b := a+1) (k := k) (by omega) (by omega)
  have r := part s (a := a) (n := n) (b := a+2) (k := k) (by omega) (by omega)
  have cost : total d a n = d a + total d (a+1) k + d (a+k+1) := by
    rw [eq,last d,front d a,show a+(k+1)=a+k+1 by omega]
  unfold offer at pay
  omega

open Classical in
theorem filter (p : Nat → Prop) (a n : Nat) :
    total (fun i => if p i then 1 else 0) a n =
      ((List.range' a n).filter (fun i => decide (p i))).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,ih,List.range'_1_concat,List.filter_append]
    by_cases hit : p (a+n) <;> simp [hit]

end Strip.PackSum
