import Strip.BridgeDB
open Lean Meta Elab Tactic Strip Strip.PropTrace
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! Check every original clause, then export the exact DIMACS used for
the independent propagation check. This file is outside the proof. -/

syntax (name := try_pair) "try_pair" : tactic
@[tactic try_pair] def test : Tactic := fun _ => withMainContext do
  let db ← BridgeDB.populate
  IO.println s!"Atoms={db.props.size-1}, clauses={db.clauses.size-1}"
  let mut text := s!"p cnf {db.props.size-1} {db.clauses.size-1}\n"
  for c in db.clauses[1:] do
    for l in c.lits do text := text ++ toString l ++ " "
    text := text ++ "0\n"
  IO.FS.writeFile "bridge31.cnf" text
  for n in [1:db.clauses.size] do
    let c := db.clauses[n]!
    check c.proof
    unless ← isDefEq (← inferType c.proof) (kind db c.lits) do
      throwError "incorrect clause at {n}, got {← inferType c.proof}, want {kind db c.lits}"
  IO.println "Checked all bridge clauses"

example : ∀ (X Y : Strip.CornerCost.Bits) (d : Fin 4) (C E : Strip.CornerCost.Bits)
    (P A Q H V R B S G W : Strip.PaletteWindow.Paint) (p : Nat → Nat) (h : Nat → Prop),
    Strip.MaskWindow.Valid X 7 9 → Strip.MaskWindow.Valid Y 13 13 → (d = 0 ∨ d = 3) →
    Strip.PaletteWindow.Rules d X C P A H V → Strip.PaletteWindow.Rules d Y E R B G W →
    Strip.PaletteWindow.Probes C P A Q → Strip.PaletteWindow.Probes E R B S →
    Strip.Bridge31.Link X Y d V W p h → True := by
  intro X Y d C E P A Q H V R B S G W p h vx vy allowed rx ry qx qy l
  try_pair
  trivial
