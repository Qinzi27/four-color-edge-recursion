import Strip.CutClauses

/-!
# Direct clauses for the two end-shape alternatives

Only one direction of each auxiliary implication is needed. A chosen
horizontal edge requires both of its endpoints, and a chosen active
column requires at least one of its twenty-two possible horizontal
edges. All addresses use the one-based indexing of the shared mask.
-/

namespace Strip.CutDB
open Lean Meta PropTrace

private def bit (X : Expr) (i j : Nat) : Build Int := do
  let x := mkApp2 X (mkNatLit i) (mkNatLit j)
  return Int.ofNat (← register (← mkEq x (mkConst ``Bool.true)))

private def hit (X : Expr) (i j : Nat) : Build Int := do
  let atIJ := fun name => mkApp3 (mkConst name) X (mkNatLit i) (mkNatLit j)
  let e := Int.ofNat (← register (atIJ ``CutClauses.Hit))
  clause #[-e,← bit X i j] (atIJ ``CutClauses.first)
  clause #[-e,← bit X i (j+1)] (atIJ ``CutClauses.second)
  return e

private def active (X : Expr) (j : Nat) : Build Int := do
  return Int.ofNat (← register (mkApp2 (mkConst ``MaskWindow.Active) X (mkNatLit j)))

private def heavyClauses (X mode : Expr) : Build Unit := do
  let yes ← mkEqRefl (mkConst ``Bool.true)
  for j in [1:19] do
    let atJ := fun name => mkApp4 (mkConst name) X mode (mkNatLit j) yes
    if j % 3 == 2 then
      clause #[← bit X 11 j] (atJ ``CutClauses.entry)
      clause #[← bit X 12 j] (atJ ``CutClauses.guardOn)
    else
      clause #[-(← bit X 12 j)] (atJ ``CutClauses.guardOff)
    if 2 ≤ j && j ≤ 16 then
      let mut hits := #[]
      for i in [1:12] do
        hits := hits.push (← hit X i j)
      clause hits (atJ ``CutClauses.cut)

private def mediumClauses (X mode : Expr) : Build Unit := do
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let mut base := #[]
  for j in CutClauses.centres do
    base := base.push (-(← bit X 6 j))
    let mut hits := #[-(← active X j)]
    for i in [1:12] do
      hits := (hits.push (← hit X i (j-1))).push (← hit X i j)
    clause hits (mkApp2 (mkConst ``CutClauses.active) X (mkNatLit j))
  for p in CutClauses.centres do
    for q in CutClauses.centres do
      if p < q then
        let mut lits := base
        let mut args := #[X,mode,mkNatLit p,mkNatLit q]
        for j in CutClauses.centres do
          if j != p && j != q then
            lits := lits.push (← active X j)
            args := args.push (mkNatLit j)
        clause lits (mkAppN (mkConst ``CutClauses.four) (args.push yes))

/-- Read the rectangle exclusion from Valid X a b and use either A X
or B X for the remaining clauses, according to the heavy flag. -/
def add (X : Expr) (a b : Nat) (v mode : Expr) (heavy : Bool) : Build Unit := do
  if heavy then heavyClauses X mode else mediumClauses X mode
  let mut sides := #[]
  for i in [2,5] do
    for j in [5:15] do
      sides := sides.push (-(← bit X i j))
  for i in [3,4] do
    for j in [5,14] do
      sides := sides.push (-(← bit X i j))
  clause sides (mkApp4 (mkConst ``CutClauses.rectangle) X (mkNatLit a) (mkNatLit b) v)

end Strip.CutDB
