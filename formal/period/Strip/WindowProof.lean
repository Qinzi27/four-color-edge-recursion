import Strip.ColourDB
import Strip.FeeDB
import Strip.CutDB

/-! A single contradiction in the variables projected from a real board. -/
namespace Strip.WindowProof
open Lean Meta Elab Tactic PropTrace

def refute (a b : Nat) (heavy : Bool) : TacticM Unit := withMainContext do
  let hyp (name : Name) : TacticM Expr := do
    return (← getLocalDeclFromUserName name).toExpr
  let X ← hyp `X
  let v ← hyp `v
  let mask := CutDB.add X a b v (← hyp `m) heavy
  let colours := ColourDB.add (← hyp `d) X (← hyp `C) (← hyp `P)
    (← hyp `L) (← hyp `H) (← hyp `V) (← hyp `r) (← hyp `allowed) 11
  let init ← prepare (mkConst ``False) (mkLambda `h .default (mkConst ``False) (mkBVar 0))
  let (_,db) ← (FeeDB.add X a b v *> mask *> colours).run init
  let trace ← solve db
  IO.println s!"Atoms={db.props.size-1}, clauses={db.clauses.size-1}, LRAT bytes={trace.utf8ByteSize}"
  let pf ← reconstruct db trace
  (← getMainGoal).assign pf
  replaceMainGoal []

syntax (name := reject_light) "reject_light " num num : tactic
syntax (name := reject_heavy) "reject_heavy " num num : tactic

private def run (stx : Syntax) (heavy : Bool) : TacticM Unit := do
  let some a := stx[1].isNatLit? | throwError "expected the first budget"
  let some b := stx[2].isNatLit? | throwError "expected the second budget"
  refute a b heavy

@[tactic reject_light] def light : Tactic := fun stx => run stx false
@[tactic reject_heavy] def heavy : Tactic := fun stx => run stx true

end Strip.WindowProof
