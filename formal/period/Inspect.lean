import Strip.WindowProof

/-! Additional test of the type of every initial clause. The kernel also
checks the actual proofs of every clause used in the five contradictions. -/
open Lean Meta Elab Tactic Strip Strip.PropTrace Strip.MaskWindow Strip.PaletteWindow
set_option maxHeartbeats 0
set_option maxRecDepth 120000

syntax (name := inspect_clauses) "inspect_clauses " num num num : tactic
@[tactic inspect_clauses] def inspectClauses : Tactic := fun stx => withMainContext do
  let some a := stx[1].isNatLit? | throwError "first bound"
  let some b := stx[2].isNatLit? | throwError "second bound"
  let some flag := stx[3].isNatLit? | throwError "case"
  let hyp (name : Name) : TacticM Expr := do return (← getLocalDeclFromUserName name).toExpr
  let X ← hyp `X
  let v ← hyp `v
  let fees := FeeDB.add X a b v
  let cuts := CutDB.add X a b v (← hyp `m) (flag == 1)
  let colours := ColourDB.add (← hyp `d) X (← hyp `C) (← hyp `P)
    (← hyp `L) (← hyp `H) (← hyp `V) (← hyp `r) (← hyp `allowed) 11
  let init ← prepare (mkConst ``False) (mkLambda `h .default (mkConst ``False) (mkBVar 0))
  let (_,s) ← (fees *> cuts *> colours).run init
  for n in [1:s.clauses.size] do
    let c := s.clauses[n]!
    check c.proof
    unless ← isDefEq (← inferType c.proof) (kind s c.lits) do
      throwError "incorrect clause at {n}"
  IO.println s!"checked {a} {b} {s.props.size-1} {s.clauses.size-1}"

example (X : CornerCost.Bits) (d : Fin 4) (C : CornerCost.Bits) (P L H V : Paint)
    (v : Valid X 6 10) (m : B X) (r : Rules d X C P L H V) (allowed : d=0 ∨ d=3) :
    Valid X 6 10 ∧ B X ∧ Rules d X C P L H V ∧ (d=0 ∨ d=3) := by
  inspect_clauses 6 10 1
  exact ⟨v,m,r,allowed⟩

example (X : CornerCost.Bits) (d : Fin 4) (C : CornerCost.Bits) (P L H V : Paint)
    (v : Valid X 6 8) (m : A X) (r : Rules d X C P L H V) (allowed : d=0 ∨ d=3) :
    Valid X 6 8 ∧ A X ∧ Rules d X C P L H V ∧ (d=0 ∨ d=3) := by
  inspect_clauses 6 8 0
  exact ⟨v,m,r,allowed⟩

example (X : CornerCost.Bits) (d : Fin 4) (C : CornerCost.Bits) (P L H V : Paint)
    (v : Valid X 7 7) (m : A X) (r : Rules d X C P L H V) (allowed : d=0 ∨ d=3) :
    Valid X 7 7 ∧ A X ∧ Rules d X C P L H V ∧ (d=0 ∨ d=3) := by
  inspect_clauses 7 7 0
  exact ⟨v,m,r,allowed⟩

example (X : CornerCost.Bits) (d : Fin 4) (C : CornerCost.Bits) (P L H V : Paint)
    (v : Valid X 7 9) (m : B X) (r : Rules d X C P L H V) (allowed : d=0 ∨ d=3) :
    Valid X 7 9 ∧ B X ∧ Rules d X C P L H V ∧ (d=0 ∨ d=3) := by
  inspect_clauses 7 9 1
  exact ⟨v,m,r,allowed⟩

example (X : CornerCost.Bits) (d : Fin 4) (C : CornerCost.Bits) (P L H V : Paint)
    (v : Valid X 8 8) (m : B X) (r : Rules d X C P L H V) (allowed : d=0 ∨ d=3) :
    Valid X 8 8 ∧ B X ∧ Rules d X C P L H V ∧ (d=0 ∨ d=3) := by
  inspect_clauses 8 8 1
  exact ⟨v,m,r,allowed⟩
