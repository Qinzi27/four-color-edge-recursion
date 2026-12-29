import Strip.Probes

/-!
# Direct colour clauses for a reflected end

Every initial clause is an instance of a theorem below or one of
the four-colour domain theorems in PropTrace. Register one atom for
the choice d = 3. The other permitted value is zero. We only need
replacement colours at the rim for the five end tests. An interior pin can
choose the missing colour against retained pins. A visible pin can
be constrained by more than one incident tree edge.
-/

namespace Strip.ColourDB
open PaletteWindow

private theorem splitSite (d : Fin 4) (x c : Bool) (p a l r t b : Fin 4)
    (h : site d x c p a l r t b) :
    (x = true → c = true → False) ∧
    (c = true → p ≠ d) ∧ (c = true → a ≠ p) ∧
    (x = true → l ≠ r) ∧ (x = true → l ≠ t) ∧ (x = true → l ≠ b) ∧
    (x = true → r ≠ t) ∧ (x = true → r ≠ b) ∧ (x = true → t ≠ b) :=
  ⟨fun tx cy => Bool.noConfusion ((h.1 tx).1.symm.trans cy),
   fun cy => (h.2 cy).1,fun cy => (h.2 cy).2,
   fun tx => (h.1 tx).2.1, fun tx => (h.1 tx).2.2.1, fun tx => (h.1 tx).2.2.2.1,
   fun tx => (h.1 tx).2.2.2.2.1, fun tx => (h.1 tx).2.2.2.2.2.1,
   fun tx => (h.1 tx).2.2.2.2.2.2⟩

private theorem zeroMiss (d p : Fin 4) (c : Bool) (ok : d = 0 ∨ d = 3)
    (guard : c = true → p ≠ d) (cy : c = true) (z : p = 0) (h : ¬ d = 3) : False :=
  guard cy (z.trans (ok.resolve_right h).symm)

private theorem threeMiss (d p : Fin 4) (c : Bool) (guard : c = true → p ≠ d)
    (cy : c = true) (z : p = 3) (h : d = 3) : False :=
  guard cy (z.trans h.symm)

private theorem neqOne (x : Bool) (p q : Fin 4) (guard : x = true → p ≠ q)
    (k : Fin 4) (yes : x = true) (a : p = k) (b : q = k) : False :=
  guard yes (a.trans b.symm)

private theorem neqTwo (c e : Bool) (p q : Fin 4)
    (guard : c = true → e = true → p ≠ q)
    (k : Fin 4) (cy : c = true) (ey : e = true) (a : p = k) (b : q = k) : False :=
  guard cy ey (a.trans b.symm)

private theorem splitFrame (c : Bool) (p a f : Fin 4) (h : frame c p a f) :
    (¬ f = 0 → False) ∧ (c = true → p = 0 → False) ∧ (c = true → a = 0 → False) :=
  ⟨fun no => no h.1,fun cy => (h.2 cy).1,fun cy => (h.2 cy).2⟩

private theorem splitEdge (x y c e : Bool) (p q a b f : Fin 4)
    (h : adjacent x y c e p q a b f) :
    (x = true → y = false → e = true ∧ f = q) ∧
    (y = true → x = false → c = true ∧ f = p) ∧
    (c = true → e = true → p ≠ q) ∧ (c = true → e = true → a ≠ q) ∧
    (c = true → e = true → b ≠ p) :=
  ⟨h.1,h.2.1,fun cy ey => (h.2.2 cy ey).1,fun cy ey => (h.2.2 cy ey).2.1,
   fun cy ey => (h.2.2 cy ey).2.2⟩

private theorem send (x y c : Bool) (f p : Fin 4)
    (h : x = true → y = false → c = true ∧ f = p) :
    (x = true → ¬ y = true → ¬ c = true → False) ∧
    (∀ k, x = true → ¬ y = true → f = k → ¬ p = k → False) ∧
    (∀ k, x = true → ¬ y = true → ¬ f = k → p = k → False) :=
  ⟨fun tx ny no => no (h tx (Bool.eq_false_iff.mpr ny)).1,
   fun _ tx ny fk no => no ((h tx (Bool.eq_false_iff.mpr ny)).2.symm.trans fk),
   fun _ tx ny no pk => no ((h tx (Bool.eq_false_iff.mpr ny)).2.trans pk)⟩

open Lean Meta PropTrace

private def sub (h : Expr) (n : Nat) : Array Expr := Id.run do
  let mut a := #[]
  let mut r := h
  for _ in [:n-1] do
    a := a.push (Expr.proj ``And 0 r)
    r := Expr.proj ``And 1 r
  return a.push r

private def bit (x : Expr) : Build Int := do
  return Int.ofNat (← register (← mkEq x (mkConst ``Bool.true)))

private def domain (x : Expr) : Build (Array Int) := do
  return (← colours x).map Int.ofNat

private def avoid (x p q h : Expr) : Build Unit := do
  let X ← bit x
  let P ← domain p
  let Q ← domain q
  let proof := mkApp4 (mkConst ``neqOne) x p q h
  for k in (← get).vals, a in P, b in Q do
    clause #[-X,-a,-b] (mkApp proof k)

private def proper (c e p q h : Expr) : Build Unit := do
  let C ← bit c
  let E ← bit e
  let P ← domain p
  let Q ← domain q
  let proof := mkApp5 (mkConst ``neqTwo) c e p q h
  for k in (← get).vals, a in P, b in Q do
    clause #[-C,-E,-a,-b] (mkApp proof k)

private def copy (x y c f p h : Expr) : Build Unit := do
  let X ← bit x
  let Y ← bit y
  let C ← bit c
  let F ← domain f
  let P ← domain p
  let pf := sub (mkAppN (mkConst ``send) #[x,y,c,f,p,h]) 3
  clause #[-X,Y,C] pf[0]!
  for k in (← get).vals, a in F, b in P do
    clause #[-X,Y,-a,b] (mkApp pf[1]! k)
    clause #[-X,Y,a,-b] (mkApp pf[2]! k)

private def atCell (f : Expr) (i j : Nat) : Expr :=
  mkApp2 f (mkNatLit i) (mkNatLit j)

private def rim (i j : Nat) : Bool := i == 1 || j == 1 || j == 18

private def addFrame (c p a f h : Expr) : Build Unit := do
  let pf := sub (mkApp5 (mkConst ``splitFrame) c p a f h) 3
  let C ← bit c
  let F ← domain f
  let P ← domain p
  let A ← domain a
  clause #[F[0]!] pf[0]!
  clause #[-C,-P[0]!] pf[1]!
  clause #[-C,-A[0]!] pf[2]!

private def addSite (d x c p a l r t b h allowed : Expr) (edge : Bool) : Build Unit := do
  let pf := sub (mkAppN (mkConst ``splitSite) #[d,x,c,p,a,l,r,t,b,h]) 9
  let X ← bit x
  let C ← bit c
  clause #[-X,-C] pf[0]!
  let P ← domain p
  let D := Int.ofNat (← register (← mkEq d (← get).vals[3]!))
  clause #[-C,-P[0]!,D] (mkApp5 (mkConst ``zeroMiss) d p c allowed pf[1]!)
  clause #[-C,-P[3]!,-D] (mkApp4 (mkConst ``threeMiss) d p c pf[1]!)
  if edge then avoid c a p pf[2]!
  avoid x l r pf[3]!
  avoid x l t pf[4]!
  avoid x l b pf[5]!
  avoid x r t pf[6]!
  avoid x r b pf[7]!
  avoid x t b pf[8]!

private def addEdge (x y c e p q a b f h : Expr) (first last : Bool) : Build Unit := do
  let pf := sub (mkAppN (mkConst ``splitEdge) #[x,y,c,e,p,q,a,b,f,h]) 5
  copy x y e f q pf[0]!
  copy y x c f p pf[1]!
  proper c e p q pf[2]!
  if first then proper c e a q pf[3]!
  if last then proper c e b p pf[4]!

private def bounds (m : Nat) : MetaM (Array Expr) := do
  let mut a := #[]
  for i in [:m+1] do
    a := a.push (← mkDecideProof (mkNatLE (mkNatLit i) (mkNatLit m)))
  return a

/-- Supply rules for rows one through depth, with all eighteen columns.
The two proofs at the end of the argument list are for Rules d X C P A H V
and d = 0 ∨ d = 3. Colour domains use the standard PropTrace values and
distinctness proofs. The last row reads the downward label, leaving the
tree bit of its lower neighbour unconstrained by these clauses. -/
def add (d X C P A H V rules allowed : Expr) (depth : Nat) (probes := false) : Build Unit := do
  unless depth ≤ 12 do throwError "colour depth exceeds twelve"
  let rim := fun i j => rim i j || (probes && i == 7 && (j == 3 || j == 16))
  let args := #[d,X,C,P,A,H,V,rules]
  let site := mkAppN (mkConst ``Rules.cell) args
  let hor := mkAppN (mkConst ``Rules.horiz) args
  let ver := mkAppN (mkConst ``Rules.vert) args
  let top := mkAppN (mkConst ``Rules.top) args
  let left := mkAppN (mkConst ``Rules.left) args
  let right := mkAppN (mkConst ``Rules.right) args
  let mut lo := #[mkConst ``True.intro]
  for k in [1:19] do
    lo := lo.push (← mkDecideProof (mkNatLE (mkNatLit 1) (mkNatLit k)))
  let h11 ← bounds 11
  let h12 ← bounds 12
  let h17 ← bounds 17
  let h18 ← bounds 18
  for i in [1:depth+1] do
    for j in [1:19] do
      let x := atCell X i j
      let c := atCell C i j
      let p := atCell P i j
      let a := atCell A i j
      let l := atCell H i (j-1)
      let r := atCell H i j
      let t := atCell V (i-1) j
      let b := atCell V i j
      let pair := fun f hi hj => mkAppN f #[mkNatLit i,mkNatLit j,lo[i]!,hi,lo[j]!,hj]
      addSite d x c p a l r t b (pair site h12[i]! h18[j]!) allowed (rim i j)
      if i == 1 then addFrame c p a t (mkApp3 top (mkNatLit j) lo[j]! h18[j]!)
      if j == 1 then addFrame c p a l (mkApp3 left (mkNatLit i) lo[i]! h12[i]!)
      if j == 18 then addFrame c p a r (mkApp3 right (mkNatLit i) lo[i]! h12[i]!)
      if j < 18 then
        addEdge x (atCell X i (j+1)) c (atCell C i (j+1))
          p (atCell P i (j+1)) a (atCell A i (j+1)) r
          (pair hor h12[i]! h17[j]!) (rim i j) (rim i (j+1))
      if i < depth then
        addEdge x (atCell X (i+1) j) c (atCell C (i+1) j)
          p (atCell P (i+1) j) a (atCell A (i+1) j) b
          (pair ver h11[i]! h18[j]!) (rim i j) (rim (i+1) j)

private def proofArg (f : Expr) : MetaM Expr := do
  let a ← whnf (← inferType f)
  return mkApp f (← mkDecideProof a.bindingDomain!)

/-- Read two sites in each of four single-pin releases. -/
def inspect (C P A Q h : Expr) : Build Unit := do
  let args := #[C,P,A,Q,h]
  for j in [1,18,4,15] do
    let ext := j == 1 || j == 18
    let y := if ext then 8 else 7
    let i := if ext then j else if j == 4 then 3 else 16
    let q := atCell Q 7 j
    let c := atCell C y i
    let a := atCell A y i
    let atJ := fun name => mkApp (mkAppN (mkConst name) args) (mkNatLit j)
    if ext then
      let v ← domain q
      clause #[-v[0]!] (← proofArg (atJ ``Probes.frame))
      avoid c q a (← proofArg (atJ ``Probes.vertical))
    else
      avoid c q a (← proofArg (mkApp (atJ ``Probes.across) (mkNatLit i)))
    for (r,k) in [(6,j),(8,j),(7,j-1),(7,j+1)] do
      if (r == y && k == i) || k == 0 || k > 18 then continue
      let v ← proofArg (mkApp3 (atJ ``Probes.retained) (mkNatLit y) (mkNatLit i) (mkNatLit k))
      let mut pf := mkApp v (mkNatLit r)
      for _ in [:4] do pf ← proofArg pf
      proper c (atCell C r k) q (atCell P r k) pf

end Strip.ColourDB
