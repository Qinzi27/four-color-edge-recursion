import Strip.MaskCut

/-! Prefix counters for the complete half-window.
The order is irrelevant to the bound, but important for propagation. -/
namespace Strip.PrefixFees
open CornerCost MaskWindow
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spot (n : Nat) : Point :=
  let r := if n < 1 then 0 else if n < 4 then 1 else if n < 9 then 2 else
           if n < 16 then 3 else if n < 25 then 4 else if n < 36 then 5 else
           if n < 49 then 6 else if n < 64 then 7 else 8
  let k := n-r*r
  if n ≥ 81 then (n/9+1,n%9+1)
  else if k < r then (k+1,r+1) else (r+1,k-r+1)

theorem perm : ((List.range 99).map spot).Perm SevenCorner.tall := by
  decide +kernel

private theorem sameSum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

def fee (X : Bits) (h : Bool) (n : Nat) : Nat :=
  LocalNine.window (view X h) (spot n).1 (spot n).2

def paid (X : Bits) (h : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => paid X h n + fee X h n

private theorem sumSnoc (l : List Nat) (x : Nat) : (l ++ [x]).sum = l.sum + x := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem total (X : Bits) (h : Bool) : paid X h 99 = half X h := by
  have e (n : Nat) : paid X h n = ((List.range n).map (fee X h)).sum := by
    induction n with
    | zero => rfl
    | succ n ih => rw [paid,ih,List.range_succ,List.map_append,List.map_cons,List.map_nil,sumSnoc]
  rw [e]
  have eq := sameSum (perm.map (fun p => LocalNine.window (view X h) p.1 p.2))
  rw [List.map_map] at eq
  exact eq

theorem start (X : Bits) (h : Bool) (k : Nat) :
    k+1 ≤ paid X h 0 → False := by simp [paid]
theorem free (n : Nat) : ¬ 0 ≤ n → False := fun bad => bad (Nat.zero_le n)
theorem carry (X : Bits) (h : Bool) (n k : Nat) :
    k ≤ paid X h n → ¬ k ≤ paid X h (n+1) → False := by rw [paid]; omega
theorem add (X : Bits) (h : Bool) (n k b : Nat) :
    k ≤ paid X h n → b ≤ fee X h n → ¬ k+b ≤ paid X h (n+1) → False := by
  rw [paid]; omega
theorem down (n k : Nat) : k+1 ≤ n → ¬ k ≤ n → False := by omega

theorem boundL (X : Bits) (a b : Nat) (v : Valid X a b) :
    a+1 ≤ paid X false 99 → False := by rw [total]; have := v.first.2; omega
theorem boundR (X : Bits) (a b : Nat) (v : Valid X a b) :
    b+1 ≤ paid X true 99 → False := by rw [total]; have := v.last.2; omega

theorem top (X : Bits) (a b : Nat) (v : Valid X a b) (j : Nat) :
    X 0 j = true → False := by simp [v.top]
theorem left (X : Bits) (a b : Nat) (v : Valid X a b) (i : Nat) :
    X i 0 = true → False := by simp [v.left]
theorem right (X : Bits) (a b : Nat) (v : Valid X a b) (i : Nat) :
    X i 19 = true → False := by simp [v.right]
theorem nw (X : Bits) (a b : Nat) (v : Valid X a b) :
    X 1 1 = true → False := by simp [v.corners.1]
theorem ne (X : Bits) (a b : Nat) (v : Valid X a b) :
    X 1 18 = true → False := by simp [v.corners.2]

end Strip.PrefixFees
