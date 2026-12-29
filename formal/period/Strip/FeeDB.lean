import Strip.FeeClauses
import Strip.PrefixFees

/-! Encoding the two budgets. The counted atoms are comparisons of natural
numbers. A trace can use only inequalities with actual Lean proofs. -/
namespace Strip.FeeDB
open Lean Meta PropTrace PrefixFees FeeClauses

private def bit (X : Expr) (i j : Nat) : Expr :=
  mkApp2 X (mkNatLit i) (mkNatLit j)

private def truth (x : Expr) : Build Nat := do
  register (← mkEq x (mkConst ``Bool.true))

private def pay (X h : Expr) (n : Nat) : Expr :=
  mkApp3 (mkConst ``paid) X h (mkNatLit n)

private def ge (t : Expr) (k : Nat) : Build Int := do
  return Int.ofNat (← register (mkNatLE (mkNatLit k) t))

private def localCost (X : Expr) (reflect : Bool) (n : Nat) : Build Unit := do
  let (i,j) := spot n
  let h := toExpr reflect
  let read := fun i j => bit X i (if reflect then 19-j else j)
  let xs := #[read i j, read i (j-1), read i (j+1), read (i-1) j, read (i+1) j,
              read (i-1) (j-1), read (i-1) (j+1), read (i+1) (j-1), read (i+1) (j+1)]
  let ids ← xs.mapM truth
  let price := mkApp3 (mkConst ``fee) X h (mkNatLit n)
  let flags ← #[0,1,2,3].mapM (ge price)
  for (name,k,ls) in (if i == 1 || j == 1 then rules1 else rules0) do
    let signs := ls.map fun (l : Int) => (if l > 0 then 1 else -1 : Int) * Int.ofNat ids[l.natAbs-1]!
    clause (signs.push flags[k]!) (mkAppN (mkConst name) xs)
  for k in [1:3] do
    clause #[-flags[k+1]!,flags[k]!] (mkApp2 (mkConst ``down) price (mkNatLit k))

private def counter (X : Expr) (reflect : Bool) (cap : Nat) (last : Expr) : Build Unit := do
  let h := toExpr reflect
  for k in [1:cap+2] do
    clause #[-(← ge (pay X h 0) k)] (mkApp3 (mkConst ``start) X h (mkNatLit (k-1)))
  for n in [:99] do
    let p := pay X h n
    let q := pay X h (n+1)
    let price := mkApp3 (mkConst ``fee) X h (mkNatLit n)
    clause #[← ge p 0] (mkApp (mkConst ``free) p)
    for k in [1:cap+2] do
      let goal ← ge q k
      clause #[-(← ge p k),goal] (mkApp4 (mkConst ``carry) X h (mkNatLit n) (mkNatLit k))
      for b in [1:min k 3 + 1] do
        clause #[-(← ge p (k-b)),-(← ge price b),goal]
          (mkApp5 (mkConst ``PrefixFees.add) X h (mkNatLit n) (mkNatLit (k-b)) (mkNatLit b))
  clause #[-(← ge (pay X h 99) (cap+1))] last

def add (X : Expr) (a b : Nat) (v : Expr)
    (tally : Expr → Bool → Nat → Expr → Build Unit := counter) : Build Unit := do
  let head := fun n => mkApp4 (mkConst n) X (mkNatLit a) (mkNatLit b) v
  let zero (i j : Nat) (pf : Expr) : Build Unit := do
    clause #[-Int.ofNat (← truth (bit X i j))] pf
  for j in [:20] do zero 0 j (mkApp (head ``top) (mkNatLit j))
  for i in [1:13] do
    zero i 0 (mkApp (head ``left) (mkNatLit i))
    zero i 19 (mkApp (head ``right) (mkNatLit i))
  zero 1 1 (head ``nw)
  zero 1 18 (head ``PrefixFees.ne)
  for h in [false,true] do
    for n in [:99] do localCost X h n
    tally X h (if h then b else a) (head (if h then ``boundR else ``boundL))

end Strip.FeeDB
