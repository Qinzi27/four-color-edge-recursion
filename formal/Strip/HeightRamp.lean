import Std

/-!
# Integer heights for ternary clean bands

These local facts concern a pair of consecutive normalized tooth values
or one scalar clip. They do not assume an extremum formula. The passage
from these facts to a band in a critical board is in the accompanying note.
-/
namespace HeightRamp

set_option maxHeartbeats 1000000

/-- At time t the normalized integer edge has three short choices
and one admissible sign for a jump of two. -/
def H (t x y : Int) : Prop :=
  x - 1 - (x+t)%2 ≤ y ∧ y ≤ x + 2 - (x+t)%2

/-- A frozen tooth cannot move. An active tooth moves by at most one. -/
def V (active : Bool) (x y : Int) : Prop :=
  x - 1 ≤ y ∧ y ≤ x + 1 ∧ (active = false → y = x)

def tooth (i : Nat) : Nat × Nat :=
  ([(0,1),(2,1),(2,0),(1,0),(1,2),(0,2)] : List (Nat × Nat))[i%6]!

def actual (t i : Nat) : Nat × Nat :=
  let p := tooth i
  if t%2 = 0 then p else (p.2,p.1)

/-- Local truth tables. Reversal on odd rows is incorporated explicitly. -/
theorem horizontal : ∀ t : Fin 2, ∀ i j : Fin 6,
    (actual t.val i.val).2 ≠ (actual t.val j.val).1 ↔
    let d := ((j.val:Int) - (i.val:Int) + 2)%6 - 2
    (-1 - ((i.val:Int)+t.val)%2 ≤ d ∧ d ≤ 2 - ((i.val:Int)+t.val)%2) := by
  decide +kernel

theorem vertical : ∀ t : Fin 2, ∀ i j : Fin 6,
    let a := actual t.val i.val
    let b := actual (t.val+1) j.val
    (a.1 ≠ b.1 ∧ a.2 ≠ b.2 ↔ (j.val+6-i.val)%6 ∈ ([0,1,5] : List Nat)) ∧
    ((a.2,a.1) = b ↔ i = j) := by
  decide +kernel

/-- No square has nonzero winding. The proposed lower edge is obtained
by vertically lifting at both columns. Its right endpoint must already
be the unique legal horizontal lift. -/
theorem square (t x y u v z : Int)
    (top : H t x y) (left : x-1 ≤ u ∧ u ≤ x+1)
    (right : y-1 ≤ v ∧ v ≤ y+1) (bottom : H (t+1) u z)
    (match6 : z%6 = v%6) : z = v := by
  unfold H at *
  omega

theorem invert (t x y : Int) : H t x y ↔ H (t+1) y x := by
  unfold H
  omega

/-- At a step where the new column is fixed, propagation from a bound
on the old column costs just one. The same proof works in reverse time. -/
theorem cone (t a b x x' y : Int)
    (one : H t x y) (two : H (t+1) x' y)
    (b1 : a ≤ x ∧ x ≤ b) (b2 : a ≤ x' ∧ x' ≤ b) :
    a - 1 ≤ y ∧ y ≤ b + 1 := by
  unfold H at *
  omega

theorem short (t x y : Int) (near : x-1 ≤ y ∧ y ≤ x+1) : H t x y := by
  unfold H
  omega

/-- Pointwise meets and joins preserve the original horizontal constraint. -/
theorem lattice (t x y u v : Int) (a : H t x y) (b : H t u v) :
    H t (min x u) (min y v) ∧ H t (max x u) (max y v) := by
  unfold H at *
  omega

theorem temporal (p : Bool) (x y u v : Int) (a : V p x y) (b : V p u v) :
    V p (min x u) (min y v) ∧ V p (max x u) (max y v) := by
  unfold V at *
  cases p <;> simp at * <;> omega

def low (A B q i : Int) := max (A-i) (B-(q-i))
def high (A B q i : Int) := min (A+i) (B+(q-i))

theorem walls (A B q i : Int) (start : 0 ≤ i) (stop : i ≤ q)
    (compat : A-q ≤ B ∧ B ≤ A+q) :
    low A B q i ≤ high A B q i ∧
    low A B q i - 1 ≤ low A B q (i+1) ∧ low A B q (i+1) ≤ low A B q i + 1 ∧
    high A B q i - 1 ≤ high A B q (i+1) ∧ high A B q (i+1) ≤ high A B q i + 1 := by
  unfold low high
  omega

theorem spread (A B q i j : Int) :
    high A B q i - low A B q j ≤ q := by
  unfold high low
  omega

/-- Number of active steps among t consecutive steps, allowing either
initial phase. A true phase moves on the first step. -/
def ticks (p : Bool) (t : Int) := (t + if p then 1 else 0) / 2

theorem skew (a b : Bool) (t : Int) :
    ticks a t - 1 ≤ ticks b t ∧ ticks b t ≤ ticks a t + 1 := by
  cases a <;> cases b <;> unfold ticks <;> simp <;> omega

theorem clock (p : Bool) (t : Int) :
    ticks p (t+1) = ticks p t + (if (t%2 = 0) = (p = true) then 1 else 0) := by
  cases p <;> simp [ticks] <;> split <;> omega

theorem ends (p : Bool) (q : Int) : ticks p 0 = 0 ∧ ticks p (2*q) = q := by
  cases p <;> simp [ticks] <;> omega

/-- A segment joining the lower and upper walls contains a change in
every column in which the replaced portion could have changed. -/
theorem keepChange (l h x y : Int) (a : l ≤ x ∧ x ≤ h) (b : l ≤ y ∧ y ≤ h)
    (ne : x ≠ y) : l < h := by omega

/-- In any window of three rows, a tooth remains frozen on at least
one of the two consecutive transitions. -/
def Rest (X : Nat → Nat → Int) (T q : Nat) : Prop :=
  ∀ t i, 0 < t → t < T → i ≤ q →
    X (t-1) i = X t i ∨ X (t+1) i = X t i

/-- Propagate the fixed value of one outer group across an arbitrary
number of teeth. Offset 1 also allows reading from the right edge. -/
theorem envelope (X : Nat → Nat → Int) (T q : Nat) (A off : Int)
    (horizontalOK : ∀ t i, t ≤ T → i < q → H (t+off) (X t i) (X t (i+1)))
    (freeze : Rest X T q) (start : ∀ t, t ≤ T → X t 0 = A)
    (i t : Nat) (ix : i ≤ q) (early : i ≤ t) (late : t+i ≤ T) :
    A-i ≤ X t i ∧ X t i ≤ A+i := by
  induction i generalizing t with
  | zero =>
    rw [start t (by omega)]
    omega
  | succ i ih =>
    have cur := ih t (by omega) (by omega) (by omega)
    have step := horizontalOK t i (by omega) (by omega)
    rcases freeze t (i+1) (by omega) (by omega) ix with prev | next
    · have other := horizontalOK (t-1) i (by omega) (by omega)
      rw [prev] at other
      rw [show (t:Int)+off = ((t-1:Nat):Int)+off+1 by omega] at step
      have z := cone _ _ _ _ _ _ other step (ih (t-1) (by omega) (by omega) (by omega)) cur
      omega
    · have other := horizontalOK (t+1) i (by omega) (by omega)
      rw [next,show ((t+1:Nat):Int)+off = (t:Int)+off+1 by omega] at other
      have z := cone _ _ _ _ _ _ step other cur (ih (t+1) (by omega) (by omega) (by omega))
      omega

theorem corridor (X : Nat → Nat → Int) (T q : Nat) (A B : Int)
    (edges : ∀ t i, t ≤ T → i < q → H t (X t i) (X t (i+1)))
    (freeze : Rest X T q)
    (left : ∀ t, t ≤ T → X t 0 = A) (right : ∀ t, t ≤ T → X t q = B)
    (i t : Nat) (ix : i ≤ q) (early : q ≤ t) (late : t+q ≤ T) :
    low A B q i ≤ X t i ∧ X t i ≤ high A B q i := by
  let Y := fun t j => X t (q-j)
  have rev (u j : Nat) (hu : u ≤ T) (hj : j < q) :
      H ((u:Int)+1) (Y u j) (Y u (j+1)) := by
    apply (invert _ _ _).mp
    unfold Y
    have step := edges u (q-(j+1)) hu (by omega)
    rw [show q-(j+1)+1 = q-j by omega] at step
    exact step
  have yr : Rest Y T q := fun u j a b _ => freeze u (q-j) a b (by omega)
  have l := envelope X T q A 0 (by simpa using edges) freeze left i t ix (by omega) (by omega)
  have r := envelope Y T q B 1 rev yr right (q-i) t (by omega) (by omega) (by omega)
  unfold Y at r
  rw [show q-(q-i) = i by omega] at r
  unfold low high
  omega

end HeightRamp
