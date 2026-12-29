import Strip.Pump
import Strip.FeeDB

/-! Balanced addition trees for the four disjoint end quarters. -/
namespace Strip.Balanced
open CornerCost PrefixFees MaskWindow

def price (X : Bits) (s : Bool) (i n : Nat) : Nat :=
  ((List.range' i n).map (fee X s)).sum

theorem full (X : Bits) (s : Bool) : price X s 0 99 = paid X s 99 := by
  suffices ∀ n, price X s 0 n = paid X s n from this 99
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paid,← ih]
    unfold price
    rw [← List.range'_append, Nat.one_mul, Nat.zero_add]
    exact Pump.weight_append _ _ _

theorem unit (X : Bits) (s : Bool) (i : Nat) : price X s i 1 = fee X s i := by
  simp [price,List.range']

theorem combine (X : Bits) (s : Bool) (i l r : Nat) :
    price X s i l + price X s (i+l) r = price X s i (l+r) := by
  unfold price
  rw [← List.range'_append,Nat.one_mul]
  exact (Pump.weight_append _ _ _).symm

theorem left (X : Bits) (s : Bool) (i l r k : Nat) :
    k ≤ price X s i l → ¬ k ≤ price X s i (l+r) → False := by
  rw [← combine]; omega
theorem right (X : Bits) (s : Bool) (i l r k : Nat) :
    k ≤ price X s (i+l) r → ¬ k ≤ price X s i (l+r) → False := by
  rw [← combine]; omega
theorem add (X : Bits) (s : Bool) (i l r k b : Nat) :
    k ≤ price X s i l → b ≤ price X s (i+l) r → ¬ k+b ≤ price X s i (l+r) → False := by
  rw [← combine]; omega

theorem single (X : Bits) (s : Bool) (i k : Nat) :
    k ≤ fee X s i → ¬ k ≤ price X s i 1 → False := by rw [unit]; omega

theorem bridge (X : Bits) (s : Bool) (k : Nat) :
    k ≤ price X s 0 99 → ¬ k ≤ paid X s 99 → False := by rw [full]; omega

open Lean Meta PropTrace

private def flag (t : Expr) (k : Nat) : Build Int := do
  return Int.ofNat (← register (mkNatLE (mkNatLit k) t))

private partial def tree (X s : Expr) (i n cap : Nat) : Build (Array Int) := do
  let N := mkNatLit
  let t := mkApp4 (mkConst ``price) X s (N i) (N n)
  let mut flags : Array Int := #[0]
  for k in [1:min (cap+1) (3*n) + 1] do
    let a ← flag t k
    if k > 1 then clause #[-a,flags[k-1]!] (mkApp2 (mkConst ``down) t (N (k-1)))
    flags := flags.push a
  if n == 1 then
    for k in [1:4] do
      let b ← flag (mkApp3 (mkConst ``fee) X s (N i)) k
      clause #[-b,flags[k]!] (mkApp4 (mkConst ``single) X s (N i) (N k))
    return flags
  let l := if n == 99 then 64 else n/2
  let r := n-l
  let p ← tree X s i l cap
  let q ← tree X s (i+l) r cap
  let base := fun name => mkApp5 (mkConst name) X s (N i) (N l) (N r)
  for k in [1:p.size] do
    clause #[-p[k]!,flags[k]!] (mkApp (base ``left) (N k))
    for b in [1:min q.size (flags.size-k)] do
      clause #[-p[k]!,-q[b]!,flags[k+b]!] (mkApp2 (base ``add) (N k) (N b))
  for b in [1:q.size] do
    clause #[-q[b]!,flags[b]!] (mkApp (base ``right) (N b))
  return flags

def count (X : Expr) (reflect : Bool) (cap : Nat) (last : Expr) : Build Unit := do
  let s := toExpr reflect
  let a ← tree X s 0 99 cap
  for k in [1:cap+2] do
    let e ← flag (mkApp3 (mkConst ``paid) X s (mkNatLit 99)) k
    clause #[-a[k]!,e] (mkApp3 (mkConst ``bridge) X s (mkNatLit k))
    if k == cap+1 then clause #[-e] last

end Strip.Balanced
