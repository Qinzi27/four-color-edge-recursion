import Strip.BridgeDB
/-! One denial for all odd heights from 23. No height is fixed in the proof. -/
namespace Strip.Bridge31
open Lean Meta Elab Tactic PropTrace
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

syntax (name := prove_bridge) "prove_bridge" : tactic
@[tactic prove_bridge] def prove : Tactic := fun _ => withMainContext do
  let db ← BridgeDB.populate
  let trace ← IO.FS.readFile "bridge31.lrat"
  IO.println s!"Atoms={db.props.size-1}, clauses={db.clauses.size-1}, LRAT bytes={trace.utf8ByteSize}"
  let pf ← reconstruct db trace
  (← getMainGoal).assign pf
  replaceMainGoal []

theorem checked : Denial := by
  intro X Y d C E P A Q H V R B S G W p h vx vy allowed rx ry qx qy l
  prove_bridge

end Strip.Bridge31
