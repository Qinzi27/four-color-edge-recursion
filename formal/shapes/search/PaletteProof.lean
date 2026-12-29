import Strip.PropTrace
import PaletteView

/-!
# Kernel proofs for decoded local colour contradictions

Each theorem rules out one local view of a specified tree mask.
Input clauses follow from the laws of Fin 4 and the view fields. The search and hint files have no logical authority.
No conclusion about the coverage of the set of windows is made here.
-/
namespace Strip.PaletteProof
open Lean Meta Elab Tactic PropTrace

open PaletteView

theorem forbid {W H A D : Nat} (v : View W H A D) (x u : Nat) (c : Fin 4)
    (h : pin W H A x u = true) (e : c.val = D) : v.s x ≠ c :=
  fun eq => v.banned x u h ((congrArg Fin.val eq).trans e)

theorem frameNe {W H A D : Nat} (v : View W H A D) (c : Fin 4)
    (diff : (0 : Fin 4) ≠ c) : v.s 0 ≠ c :=
  fun eq => diff (v.fixed.symm.trans eq)

private structure Input where
  cells : Array Expr
  bans : Std.HashMap (Nat × Nat) Expr := {}
  pairs : Std.HashMap (Nat × Nat) Expr := {}

private def atCell (s : Input) (i : Nat) : Expr := s.cells[i]!

private def ban (s : Input) (i a : Nat) : MetaM Expr := do
  let some pf := s.bans[(i,a)]? | throwError "no reason for exclusion {i} {a}"
  return pf

/-- Only the indicated field of the View is applied. All coordinates
    and the mask are checked by reduction in the kernel. -/
private def decode (db : DB) (v : Expr) (args : Array Expr)
    (lines : List String) (n : Nat) : MetaM Input := do
  let some slots := ((lines.headD "").splitOn " ").mapM String.toNat?
    | throwError "invalid address list"
  unless slots.length == n/4 do throwError "wrong number of slots"
  let app (name : Name) := mkApp (mkAppN (mkConst name) args) v
  let f := app ``View.s
  let mut s : Input := {cells := slots.toArray.map (fun a => mkApp f (mkRawNatLit a))}
  let yes ← mkEqRefl (toExpr true)
  for line in lines.tail do
    let tag::l := line.splitOn " " | throwError "missing reason"
    let some (i::j::rest) := l.mapM String.toNat? | throwError "bad reason"
    let call (name : Name) := mkAppN (app name) ((rest.map mkRawNatLit).toArray)
    let field (name : Name) := mkApp (call name) yes
    match tag with
    | "fixed" =>
      let pf := mkApp2 (app ``frameNe) db.vals[j]! db.diff[j]!
      s := {s with bans := s.bans.insert (i,j) pf}
    | "absent" =>
      let pf := mkApp3 (call ``forbid) db.vals[j]! yes (← mkEqRefl (mkRawNatLit j))
      s := {s with bans := s.bans.insert (i,j) pf}
    | "border" | "borderAlt" =>
      let pf := field (if tag == "border" then ``View.border else ``View.borderAlt)
      s := {s with bans := s.bans.insert (i,j) pf}
    | "changed" | "proper" | "release" | "different" =>
      let method := match tag with
        | "changed" => ``View.changed
        | "proper" => ``View.proper
        | "release" => ``View.release
        | _ => ``View.different
      s := {s with pairs := s.pairs.insert (i,j) (field method)}
    | _ => throwError "unrecognized reason"
  return s

/-- Positive literals for the allowed domain of one colour slot. Supply
    the exclusions for the other colours to the four-way totality lemma. -/
private def domain (db : DB) (s : Input) (lits : Array Int) (i : Nat) : MetaM Expr := do
  let mut e := mkApp (mkConst ``finTotal) (atCell s i)
  let mut used := 0
  for a in [:4] do
    let l := Int.ofNat (4*i+a+1)
    if lits.contains l then
      e := mkApp e (mkBVar (lits.size-1-used))
      used := used+1
    else
      e := mkApp e (← ban s i a)
  unless used == lits.size do throwError "invalid positive clause"
  return lits.foldr (fun l z => .lam `u (litTy db (-l)) z .default) e

/-- Each negative binary clause comes either from uniqueness within
    a slot or from inequality of two slots. -/
private def initial (db : DB) (s : Input) (lits : Array Int) : MetaM Expr := do
  let x := lits[0]!.natAbs-1
  let i := x/4
  let a := x%4
  if lits[0]! > 0 then return ← domain db s lits i
  if lits.size == 1 then return ← ban s i a
  unless lits.size == 2 && lits[1]! < 0 do throwError "not a negative pair"
  let y := lits[1]!.natAbs-1
  let j := y/4
  let b := y%4
  if i == j then
    unless a != b do throwError "repeated literal"
    return mkApp4 (mkConst ``finDiff) (atCell s i) db.vals[a]! db.vals[b]! db.diff[4*a+b]!
  unless a == b do throwError "different colours on distinct slots"
  let some h := s.pairs[(i,j)]? | throwError "missing inequality"
  return mkApp4 (mkConst ``copy3) (atCell s i) (atCell s j) db.vals[a]! h

private def load (v : Expr) (raw : String) : MetaM (DB × String) := do
  let lines := raw.trim.splitOn "\n"
  let head := (lines.headD "").splitOn " "
  let [some n, some k, some m] := head.map String.toNat? | throwError "invalid header"
  unless n%4 == 0 && n > 0 && k > 0 && lines.length > k+m+1 do
    throwError "invalid sizes"
  let mut db : DB := {}
  for ha : a in [:4] do
    db := {db with vals := db.vals.push (toExpr (⟨a,by simpa using ha.upper⟩ : Fin 4))}
  for a in db.vals do
    for b in db.vals do
      let e ← if a == b then pure a else mkDecideProof (mkNot (← mkEq a b))
      db := {db with diff := db.diff.push e}
  let args := (← inferType v).getAppArgs
  let s ← decode db v args (lines.tail.take m) n
  for i in [:n/4] do
    for a in db.vals do
      db := {db with props := db.props.push (← mkEq (atCell s i) a)}
  for line in (lines.tail.drop m).take k do
    let some xs := (line.splitOn " ").mapM String.toInt? | throwError "bad literal"
    unless !xs.isEmpty && xs.all (fun l => l != 0 && l.natAbs ≤ n) do
      throwError "literal out of range"
    let ls := xs.toArray
    let pf ← initial db s ls
    db := {db with clauses := db.clauses.push ⟨ls,pf⟩}
  return (db, String.intercalate "\n" (lines.drop (k+m+1)))

syntax (name := palette_proof) "palette_proof " str : tactic
@[tactic palette_proof] def provePalette : Tactic := fun stx => withMainContext do
  let `(tactic| palette_proof $file:str) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let s := (← getLocalDeclFromUserName (Name.mkSimple "v")).toExpr
  let (db,trace) ← load s (← IO.FS.readFile file.getString)
  g.assign (← reconstruct db trace)
  replaceMainGoal []

end Strip.PaletteProof
