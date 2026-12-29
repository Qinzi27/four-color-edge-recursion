import Strip.Balanced
import Strip.Bridge31
import Strip.ColourDB
import Strip.FeeDB

/-! LRAT input lemmas for a pair of ends. Every counter is the
value of a sum of natural numbers checked by the kernel. -/
namespace Strip.BridgeDB
open Lean Meta Elab Tactic PropTrace Bridge31
set_option maxHeartbeats 6000000

abbrev N := mkNatLit
private def ge (x : Expr) (k : Nat) : Build Int := do
  return Int.ofNat (← register (mkNatLE (N k) x))
private def bit (X : Expr) (i j : Nat) : Build Int := do
  return Int.ofNat (← register (← mkEq (mkApp2 X (N i) (N j)) (toExpr true)))
private def val (x : Expr) : Build Int := do return Int.ofNat (← register x)
private def arg (f : Expr) : MetaM Expr := do
  return mkApp f (← mkDecideProof (← whnf (← inferType f)).bindingDomain!)
private def index (f : Expr) (k : Nat) : MetaM Expr := do return ← arg (← arg (mkApp f (N k)))
private def field (s : Expr) (b : Bool) : Expr := Expr.proj ``And (if b then 1 else 0) s

private theorem both (X : CornerCost.Bits) (i j : Nat) :
    ¬ edge X i j → X i j = true → X (i+1) j = true → False := fun no x y => no ⟨x,y⟩

private def vertical (X : Expr) (i j : Nat) : Build Int := do
  let f := fun n => mkApp3 (mkConst n) X (N i) (N j)
  let e ← val (f ``edge)
  clause #[-e,← bit X i j] (f ``one)
  clause #[-e,← bit X (i+1) j] (f ``two)
  if i == 11 then clause #[e,-(← bit X i j),-(← bit X (i+1) j)] (f ``both)
  return e

private def cut (X Y h : Expr) (link : Name → Expr) : Build Unit := do
  for i in [2:12] do
    for x in [X,Y], nm in [``Link.front,``Link.back] do
      let mut a := #[]
      for j in [1:19] do a := a.push (← vertical x i j)
      clause a (mkApp3 (mkConst ``along) x (N i) (← index (link nm) i))
  for j in [2:17] do
    let mut a := #[← val (mkApp h (N j))]
    for i in [1:12] do
      for x in [X,Y] do
        let f := fun n => mkApp3 (mkConst n) x (N i) (N j)
        let e ← val (f ``CutClauses.Hit)
        clause #[-e,← bit x i j] (f ``CutClauses.first)
        clause #[-e,← bit x i (j+1)] (f ``CutClauses.second)
        a := a.push e
    clause a (mkApp5 (mkConst ``across) X Y h (N j) (← index (link ``Link.across) j))
  clause #[-(← val (mkApp h (N 0)))] (link ``Link.left)
  clause #[-(← val (mkApp h (N 18)))] (link ``Link.right)

private def charged (X : Expr) (r : Bool) : Expr :=
  mkApp3 (mkConst ``PrefixFees.paid) X (toExpr r) (N 99)
private def amount (p : Expr) (n : Nat) : Expr := mkApp2 (mkConst ``total) p (N n)

private def counter (p : Expr) : Build Unit := do
  for n in [:19] do
    let g := amount p n
    clause #[← ge g 0] (mkApp (mkConst ``PrefixFees.free) g)
    if n == 0 then
      for k in [1:9] do clause #[-(← ge g k)] (mkApp2 (mkConst ``start) p (N (k-1)))
      continue
    let f := amount p (n-1)
    let b := mkApp p (N n)
    clause #[-(← ge b 2),← ge b 1] (mkApp2 (mkConst ``PrefixFees.down) b (N 1))
    for k in [1:9] do
      let e ← ge g k
      clause #[-(← ge f k),e] (mkApp3 (mkConst ``carry) p (N (n-1)) (N k))
      for a in [1:min k 2+1] do
        clause #[-(← ge f (k-a)),-(← ge b a),e]
          (mkApp4 (mkConst ``step) p (N (n-1)) (N (k-a)) (N a))

private theorem translate (X Y : CornerCost.Bits) (e : Nat)
    (q : WholeBudget.Bounds (MaskWindow.half X false) (MaskWindow.half X true)
      (MaskWindow.half Y false) (MaskWindow.half Y true) e) :
    WholeBudget.Bounds (PrefixFees.paid X false 99) (PrefixFees.paid X true 99)
      (PrefixFees.paid Y false 99) (PrefixFees.paid Y true 99) e := by
  simp only [PrefixFees.total]; exact q

private def groups (X Y p vx vy bill : Expr) : Build Unit := do
  counter p
  for x in [X,Y], a in [7,13], b in [9,13], v in [vx,vy] do
    for side in [false,true] do
      clause #[← ge (charged x side) 6] (mkApp5 (mkConst ``six) x (N a) (N b) v (toExpr side))
  let a := charged X false
  let b := charged X true
  let c := charged Y false
  let d := charged Y true
  let e := amount p 18
  let bill := mkApp4 (mkConst ``translate) X Y e bill
  let f := fun n => mkApp5 (mkConst n) a b c d e
  for i in [6:9] do
    clause #[-(← ge a i),← ge b i] (mkApp2 (f ``order) (N i) bill)
    clause #[-(← ge a i),-(← ge b (16-i))] (mkApp2 (f ``small) (N i) bill)
  for i in [:3] do
    for j in [:min 5 (9-i)] do
      for k in [:9-i-j] do
        for l in [:9-i-j-k] do
          let r := 8-i-j-k-l
          let proof ← arg (mkAppN (f ``limit) #[N i,N j,N k,N l,N r,bill])
          clause #[-(← ge a (6+i)),-(← ge b (6+j)),-(← ge c (6+k)),
            -(← ge d (6+l)),-(← ge e r)] proof

private theorem inter (p : Nat) (a b c d : Prop)
    (s : p=0 → (a ↔ b) ∧ (c ↔ d)) :
    ((a → ¬ b → ¬ 1 ≤ p → False) ∧ (b → ¬ a → ¬ 1 ≤ p → False)) ∧
    ((c → ¬ d → ¬ 1 ≤ p → False) ∧ (d → ¬ c → ¬ 1 ≤ p → False)) :=
  ⟨flipZero p a b (fun z => (s z).1),flipZero p c d (fun z => (s z).2)⟩

private def seam (X Y d V W p h allowed : Expr) (link : Name → Expr) : Build Unit := do
  let eq3 ← mkEq d (← get).vals[3]!
  let D ← val eq3
  let miss := mkApp2 (mkConst ``force) d allowed
  for j in [1:19] do
    let e := fun x => mkApp3 (mkConst ``edge) x (N 11) (N j)
    let a ← val (e X)
    let b ← val (e Y)
    let l := mkApp h (N (j-1))
    let r := mkApp h (N j)
    let z := mkApp p (N j)
    let c ← ge z 1
    let t ← ge z 2
    let pf := mkAppN (mkConst ``inter) #[z,l,r,e X,e Y,← index (link ``Link.zero) j]
    for x in [← val l,a], y in [← val r,b], on in [false,true] do
      clause #[-x,y,c] (field (field pf on) false)
      clause #[-y,x,c] (field (field pf on) true)
    if j < 2 || j > 17 then continue
    let top ← colours (mkApp2 V (N 11) (N j))
    let bot ← colours (mkApp2 W (N 11) (N j))
    let proof ← index (link ``oppose) j
    for k in [0,3] do
      let other := k == 3
      let guard := if other then -D else D
      let crit := if other then eq3 else mkNot eq3
      let funs := mkApp3 proof (← get).vals[k]! crit (field miss other)
      let low : Array Int := #[-a,-b,c,guard]
      let high : Array Int := #[-a,-b,t,← bit X 11 (j-1),← bit X 11 (j+1),
        ← bit Y 11 (j-1),← bit Y 11 (j+1),guard]
      for base in [low,high], extra in [false,true] do
        let first := field funs extra
        for pos in [false,true] do
          let left := if pos then (top[k]! : Int) else -(top[k]! : Int)
          let right := if pos then (bot[k]! : Int) else -(bot[k]! : Int)
          let use := if extra then (9 : Nat) else 4
          let pf ← forallBoundedTelescope (← inferType first) (some (if extra then 8 else use))
              fun xs _ => mkLambdaFVars xs (field (mkAppN first xs) pos)
          clause (base ++ #[left,right]) pf

def populate : TacticM DB := withMainContext do
  let hyp (name : Name) : TacticM Expr := do return (← getLocalDeclFromUserName name).toExpr
  let X ← hyp `X
  let Y ← hyp `Y
  let d ← hyp `d
  let C ← hyp `C
  let E ← hyp `E
  let P ← hyp `P
  let A ← hyp `A
  let R ← hyp `R
  let B ← hyp `B
  let V ← hyp `V
  let W ← hyp `W
  let p ← hyp `p
  let h ← hyp `h
  let vx ← hyp `vx
  let vy ← hyp `vy
  let allowed ← hyp `allowed
  let l ← hyp `l
  let link := fun nm => mkAppN (mkConst nm) #[X,Y,d,V,W,p,h,l]
  let rulesX := ColourDB.add d X C P A (← hyp `H) V (← hyp `rx) allowed 11 true
  let rulesY := ColourDB.add d Y E R B (← hyp `G) W (← hyp `ry) allowed 11 true
  let probeX := ColourDB.inspect C P A (← hyp `Q) (← hyp `qx)
  let probeY := ColourDB.inspect E R B (← hyp `S) (← hyp `qy)
  let init ← prepare (mkConst ``False) (mkLambda `f .default (mkConst ``False) (mkBVar 0))
  let (_,db) ← (FeeDB.add X 7 9 vx Balanced.count *> FeeDB.add Y 13 13 vy Balanced.count *>
    rulesX *> rulesY *> probeX *> probeY *> cut X Y h link *>
    seam X Y d V W p h allowed link *> groups X Y p vx vy (link ``Link.bill)).run init
  return db

end Strip.BridgeDB
