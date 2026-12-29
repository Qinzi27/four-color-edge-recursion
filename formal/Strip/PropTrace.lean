import Lean

/-!
# Reconstructing a propositional proof

The search procedure supplies a list of suggested unit propagations.
Each propagated literal becomes an ordinary application of a lemma.
Only the resulting proof term is retained. Malformed suggestions cannot
prove a theorem. The checker of the proof terms is Lean's own kernel.
-/

namespace Strip.PropTrace

open Lean Meta Elab Tactic

theorem and1 (p q : Prop) (a : p ∧ q) (b : ¬p) : False := b a.1
theorem and2 (p q : Prop) (a : p ∧ q) (b : ¬q) : False := b a.2
theorem and3 (p q : Prop) (a : ¬(p ∧ q)) (b : p) (c : q) : False := a ⟨b,c⟩
theorem or1 (p q : Prop) (a : ¬(p ∨ q)) (b : p) : False := a (.inl b)
theorem or2 (p q : Prop) (a : ¬(p ∨ q)) (b : q) : False := a (.inr b)
theorem or3 (p q : Prop) (a : p ∨ q) (b : ¬p) (c : ¬q) : False := a.elim b c
theorem imp1 (p q : Prop) (a : ¬(p → q)) (b : ¬p) : False :=
  a fun h => False.elim (b h)
theorem imp2 (p q : Prop) (a : ¬(p → q)) (b : q) : False := a fun _ => b
theorem imp3 (p q : Prop) (a : p → q) (b : p) (c : ¬q) : False := c (a b)
theorem bool1 (a : Bool) (b : a = true) (c : a = false) : False := by simp [b] at c
theorem bool2 (a : Bool) (b : a ≠ true) (c : a ≠ false) : False := by cases a <;> simp_all
theorem finTotal (c : Fin 4) (a : c ≠ 0) (b : c ≠ 1) (d : c ≠ 2) (e : c ≠ 3) : False := by
  omega
theorem finDiff (p i j : Fin 4) (ne : i ≠ j) (a : p = i) (b : p = j) : False :=
  ne (a.symm.trans b)
theorem copy1 (p q i : Fin 4) (a : p = q) (b : p = i) (c : q ≠ i) : False :=
  c (a.symm.trans b)
theorem copy2 (p q i : Fin 4) (a : p = q) (b : q = i) (c : p ≠ i) : False :=
  c (a.trans b)
theorem copy3 (p q i : Fin 4) (a : p ≠ q) (b : p = i) (c : q = i) : False :=
  a (b.trans c.symm)
theorem hold (p : Prop) (a : p) (b : ¬p) : False := b a
theorem tru (h : ¬True) : False := h trivial
theorem fls (h : False) : False := h

/-- A clause is represented in continuation form. For example, the
clause p or not q has a proof of the type (¬p) → q → False. -/
structure Clause where
  lits : Array Int
  proof : Expr
deriving Inhabited

structure DB where
  ids : Std.HashMap Expr Nat := {}
  props : Array Expr := #[mkConst ``False]
  clauses : Array Clause := #[default]
  colours : Std.HashMap Expr (Array Nat) := {}
  bits : Std.HashMap Expr (Nat × Nat) := {}
  seen : Std.HashMap Expr Nat := {}
  fins : Array Expr := #[]
  vals : Array Expr := #[]
  diff : Array Expr := #[]
deriving Inhabited

abbrev Build := StateT DB MetaM

def register (p : Expr) : Build Nat := do
  if let some i := (← get).ids[p]? then return i
  let i := (← get).props.size
  modify fun s => {s with ids := s.ids.insert p i, props := s.props.push p}
  return i

def clause (l : Array Int) (e : Expr) : Build Unit := do
  modify fun s => {s with clauses := s.clauses.push ⟨l,e⟩}

def colours (p : Expr) : Build (Array Nat) := do
  if let some a := (← get).colours[p]? then return a
  let vals := (← get).vals
  let mut c := #[]
  for v in vals do c := c.push (← register (← mkEq p v))
  clause (c.map Int.ofNat) (mkApp (mkConst ``finTotal) p)
  for i in [:4] do
    for j in [i+1:4] do
      clause #[-(c[i]! : Int),-(c[j]! : Int)]
        (mkApp4 (mkConst ``finDiff) p vals[i]! vals[j]! (← get).diff[4*i+j]!)
  modify fun s => {s with colours := s.colours.insert p c}
  return c

def bits (p : Expr) : Build (Nat × Nat) := do
  if let some a := (← get).bits[p]? then return a
  let i ← register (← mkEq p (toExpr true))
  let j ← register (← mkEq p (toExpr false))
  clause #[-(i : Int),-(j : Int)] (mkApp (mkConst ``bool1) p)
  clause #[i,j] (mkApp (mkConst ``bool2) p)
  modify fun s => {s with bits := s.bits.insert p (i,j)}
  return (i,j)

/-- Reduce the column argument to a canonical numeral, retaining the row variable. -/
def canon (v : Expr) : Build Expr := do
  let v ← whnf v
  let .proj nm k e := v | return v
  let e ← whnf e
  if e.isApp && e.appFn!.isFVar then
    let i ← whnf (mkApp2 (mkConst ``Fin.val) (mkRawNatLit 15) e.appArg!)
    if let some j := i.rawNatLit? then
      return .proj nm k (mkApp e.appFn! (← get).fins[j]!)
  return v

def eqLit (ty p q : Expr) : Build Nat := do
  let p ← canon p
  let q ← canon q
  if ty.isConstOf ``Bool then
    let (i,j) ← bits p
    if p.isConstOf ``Bool.true || p.isConstOf ``Bool.false then
      let k := if p.isConstOf ``Bool.true then i else j
      clause #[k] (mkApp2 (mkConst ``hold) (← get).props[k]! (← mkEqRefl p))
    if q.isConstOf ``Bool.true then return i
    if q.isConstOf ``Bool.false then return j
    throwError "expected a Boolean test, found {p} = {q}"
  unless ty.isAppOf ``Fin do throwError "unexpected equality: {p} = {q} at {ty}"
  let a ← colours p
  if !q.hasFVar then
    for v in (← get).vals, i in a do
      if ← isDefEq v q then return i
  let b ← colours q
  let e ← mkEq p q
  if let some i := (← get).ids[e]? then return i
  let i ← register e
  for v in (← get).vals, l in a, r in b do
    clause #[-(i : Int),-(l : Int),r] (mkApp3 (mkConst ``copy1) p q v)
    clause #[-(i : Int),-(r : Int),l] (mkApp3 (mkConst ``copy2) p q v)
    clause #[i,-(l : Int),-(r : Int)] (mkApp3 (mkConst ``copy3) p q v)
  return i

/-- Give each compound proposition a variable, with both directions
of its defining truth table certified by the lemmas above. -/
partial def encode (raw : Expr) : Build Nat := do
  let raw := raw.consumeMData
  if let some i := (← get).seen[raw]? then return i
  let p ← whnf raw
  let i ← inner p
  modify fun s => {s with seen := s.seen.insert raw i}
  return i
where
  inner (p : Expr) : Build Nat := do
    if p.isAppOfArity ``Eq 3 then
      return ← eqLit p.appFn!.appFn!.appArg! p.appFn!.appArg! p.appArg!
    if p.isConstOf ``True || p.isConstOf ``False then
      if let some i := (← get).ids[p]? then return i
      let i ← register p
      if p.isConstOf ``True then clause #[i] (mkConst ``tru)
      else clause #[-(i : Int)] (mkConst ``fls)
      return i
    let (a,b) ← if p.isForall && !p.bindingBody!.hasLooseBVars then
        pure (p.bindingDomain!,p.bindingBody!)
      else if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 then
        pure (p.appFn!.appArg!,p.appArg!)
      else throwError "unexpected proposition {p}"
    let l ← encode a
    let r ← encode b
    let x := (← get).props[l]!
    let y := (← get).props[r]!
    let e ← if p.isForall then mkArrow x y else pure (mkApp2 p.appFn!.appFn! x y)
    if let some i := (← get).ids[e]? then return i
    let i ← register e
    let u : Int := i
    let v : Int := l
    let w : Int := r
    let app := fun t => mkApp2 (mkConst t) x y
    if p.isAppOf ``And then
      clause #[-u,v] (app ``and1)
      clause #[-u,w] (app ``and2)
      clause #[u,-v,-w] (app ``and3)
    else if p.isAppOf ``Or then
      clause #[u,-v] (app ``or1)
      clause #[u,-w] (app ``or2)
      clause #[-u,v,w] (app ``or3)
    else
      clause #[u,v] (app ``imp1)
      clause #[u,-w] (app ``imp2)
      clause #[-u,-v,w] (app ``imp3)
    return i

def prepare (goal h : Expr) : MetaM DB := do
  let mut s : DB := {}
  for hi : i in [:15] do
    s := {s with fins := s.fins.push (toExpr (⟨i,by simpa using hi.upper⟩ : Fin 15))}
  for hi : i in [:4] do
    s := {s with vals := s.vals.push (toExpr (⟨i,by simpa using hi.upper⟩ : Fin 4))}
  for a in s.vals do
    for b in s.vals do
      let proof ← if a == b then pure a else mkDecideProof (mkNot (← mkEq a b))
      s := {s with diff := s.diff.push proof}
  let (k,t) ← (encode goal).run s
  return {t with clauses := t.clauses.push ⟨#[-(k : Int)],h⟩}

/-- Only the executable accompanying the invoking Lean distribution is used.
A model, failure, or absence of an empty clause cannot close a goal. -/
def solve (db : DB) : IO String := do
  let mut text := s!"p cnf {db.props.size-1} {db.clauses.size-1}\n"
  for c in db.clauses[1:] do
    for l in c.lits do text := text ++ toString l ++ " "
    text := text ++ "0\n"
  IO.FS.withTempDir fun dir => do
    let cnf := dir / "input.cnf"
    let cert := dir / "proof.lrat"
    IO.FS.writeFile cnf text
    let exe := (← IO.appDir) / "cadical"
    let result ← IO.Process.output {cmd := exe.toString, args := #[
      "--lrat","--no-binary","--plain","-q",cnf.toString,cert.toString]}
    unless result.exitCode == 20 do
      throw <| IO.userError s!"no refutation: {result.exitCode} {result.stdout.take 600} {result.stderr}"
    IO.FS.readFile cert

structure Step where
  lits : Array Int
  hints : Array Nat
deriving Inhabited

def parse (base : Nat) (trace : String) : MetaM (Array Step) := do
  let mut out := #[]
  for line in trace.splitOn "\n" do
    if line.isEmpty then continue
    let parts := (line.splitOn " ").toArray
    if parts[1]! == "d" then continue
    let some j := parts[0]!.toNat? | throwError "bad clause index"
    unless j == base+out.size do throwError "nonsequential trace {j} {base+out.size}"
    let mut ls := #[]
    let mut hs := #[]
    let mut ended := false
    for s in parts[1:] do
      if s.isEmpty then continue
      if s == "0" then
        if ended then break
        ended := true
        continue
      if ended then
        let some h := s.toNat? | throwError "not a unit propagation trace"
        unless 0 < h && h < j do throwError "invalid predecessor {h} for {j}"
        hs := hs.push h
      else
        let some l := s.toInt? | throwError "invalid literal"
        ls := ls.push l
    out := out.push (Step.mk ls hs)
    if ls.isEmpty then return out
  throwError "no empty clause"

def litTy (s : DB) (l : Int) : Expr :=
  let p := s.props[l.natAbs]!
  if l > 0 then p else mkNot p

def kind (s : DB) (ls : Array Int) : Expr :=
  ls.foldr (fun l e => .forallE `d (litTy s (-l)) e .default) (mkConst ``False)

/-- Under the negations of the conclusion literals, apply each reason
clause to already established facts. A remaining positive literal is
obtained by contradiction. A remaining negative one is a function into
False. Local binders share the intermediate deductions within a clause. -/
def localProof (s : DB) (steps : Array Step) (positions : Array Nat)
    (old : Nat) (st : Step) : MetaM Expr := do
  let mut binders : Array (Expr × Expr) := #[]
  let mut known : Std.HashMap Int Nat := {}
  let mut count := old
  for l in st.lits do
    known := known.insert (-l) count
    count := count+1
  for idx in st.hints do
    let pre := idx < s.clauses.size
    let key := idx-s.clauses.size
    let ls := if pre then s.clauses[idx]!.lits else steps[key]!.lits
    let mut fresh := 0
    let mut skip := false
    for l in ls do
      if known.contains l then
        skip := true
        break
      if !known.contains (-l) then
        if fresh != 0 && fresh != l then throwError "nonunit hint {idx} in {st.hints}"
        fresh := l
    if skip then continue
    let off := count + (if fresh == 0 then 0 else 1)
    let mut e := if pre then s.clauses[idx]!.proof else mkBVar (off-1-positions[key]!)
    for l in ls do
      e := mkApp e (mkBVar (if l == fresh then 0 else off-1-known[-l]!))
    if fresh == 0 then
      let body := binders.foldr (fun z b => Expr.letE `unit z.1 z.2 b true) e
      return st.lits.foldr (fun l b => .lam `d (litTy s (-l)) b .default) body
    let z := Expr.lam `u (litTy s (-fresh)) e .default
    let ty := litTy s fresh
    let proof := if fresh > 0 then mkApp2 (mkConst ``Classical.byContradiction) ty z else z
    binders := binders.push (ty,proof)
    known := known.insert fresh count
    count := count+1
  throwError "no contradiction at end of hints"

/-- Traverse the proof backwards from the empty clause, then bind the
used clauses in dependency order. The final proof has no SAT premises. -/
def reconstruct (s : DB) (trace : String) : MetaM Expr := do
  let base := s.clauses.size
  let steps ← parse base trace
  let mut use := Array.replicate steps.size false
  use := use.set! (steps.size-1) true
  for i in [:steps.size] do
    let k := steps.size-1-i
    if use[k]! then
      for h in steps[k]!.hints do
        if h ≥ base then use := use.set! (h-base) true
  let mut positions := Array.replicate steps.size 0
  let mut binders : Array (Expr × Expr) := #[]
  for st in steps, keep in use, i in [:steps.size] do
    if !keep then continue
    let proof ← localProof s steps positions binders.size st
    if st.lits.isEmpty then
      return binders.foldr (fun z b => .letE `rup z.1 z.2 b true) proof
    positions := positions.set! i binders.size
    binders := binders.push (kind s st.lits,proof)
  throwError "no refutation"

syntax (name := window_proof) "window_proof" : tactic
@[tactic window_proof] def proveWindow : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let p ← g.getType
  let pf ← withLocalDeclD `opposite (mkNot p) fun h => do
    let db ← prepare p h
    let trace ← solve db
    let proof ← reconstruct db trace
    mkLambdaFVars #[h] proof
  g.assign (mkApp2 (mkConst ``Classical.byContradiction) p pf)
  replaceMainGoal []

end Strip.PropTrace
