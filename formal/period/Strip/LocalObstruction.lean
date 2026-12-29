import Strip.PackFinite

/-!
# Limit of independent local bills
These rows form arbitrarily long open strips passing the existing
width-eighteen five-row tests. They do not form an actual critical
tree. The six separate vertical lines give no horizontal crossing.
-/
namespace Strip.LocalObstruction
open PackTile PackWindow
set_option maxRecDepth 70000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 60000

def tree (j : Nat) : Bool := [1,3,6,9,12,15].contains j

def pin (p : Bool) (j : Nat) : Fin 4 :=
  if [0,4,7,10,13,16].contains j == p then 2 else 3

def row (p : Bool) : Row := fun i =>
  if tree i.val then
    ⟨true,false,if p then 0 else 1,pin p (i.val-1),if p then 1 else 0,pin p (i.val+1)⟩
  else
    let c := pin p i.val
    ⟨false,i.val == 17,c,c,c,c⟩

def fee (i : Fin 18) : Nat :=
  PackFees.fee (tree i.val) (i.val == 17) (if i.val=0 then false else tree (i.val-1))
    (tree (i.val+1)) (tree i.val) (tree i.val)
    (if i.val=0 then false else tree (i.val-1)) (tree (i.val+1))
    (if i.val=0 then false else tree (i.val-1)) (tree (i.val+1)) i

theorem bill : ((List.finRange 18).map fee).sum = 3 ∧
    ((List.finRange 18).filter fun i => tree i.val).length = 6 := by
  decide +kernel

theorem lineOK (p : Bool) : line (row p) := by
  unfold line allC Good Pin pairs Link X
  cases p <;> decide +kernel

theorem stackOK (p : Bool) : stack (row p) (row (!p)) := by
  unfold stack allC pairs Link X
  cases p <;> decide +kernel

theorem parallelOK (p : Bool) : top (row p) ∧ bot (row p) := by
  unfold top bot pairs Parallel Pin
  cases p <;> decide +kernel

theorem localOK (p : Bool) :
    localRow (row (!p)) (row p) (row (!p)) ∧ anyC (X (row p)) := by
  unfold localRow backed defect notFull allC pairs anyC P U X
  cases p <;> decide +kernel

theorem accepted (p : Bool) :
    admissible (row p) (row (!p)) (row p) (row (!p)) (row p) := by
  have q := stackOK (!p)
  have t := localOK (!p)
  rw [Bool.not_not] at q t
  exact ⟨lineOK p,lineOK _,lineOK p,lineOK _,lineOK p,
    stackOK p,q,stackOK p,q,(parallelOK p).1,(parallelOK p).2,
    t.1,(localOK p).1,t.1,(localOK p).2⟩


theorem endpoints : rimN (row true) ∧ rimS (row false) := by
  unfold rimN rimS allC X
  decide +kernel

theorem contacts (p : Bool) : cross (row p) (row (!p)) := by
  unfold cross anyC X
  cases p <;> decide +kernel

theorem horizontal (p : Bool) :
    pairs (fun i j => X (row p) i → X (row p) j → False) := by
  unfold pairs X
  cases p <;> decide +kernel

theorem state (p : Bool) (i : Fin 18) :
    (row p i).x = tree i.val ∧ (row p i).u = (i.val == 17) := by
  revert p i
  decide +kernel

def cost (t b : Bool) :=
  ((List.finRange 18).map (PackFees.costAt
    (fun y j => (if y=0 then t else if y=2 then b else true) && tree j)
    (fun _ j => j==17) 1)).sum

theorem fees : cost true true = 3 ∧ cost true false + 6 = 9 ∧ cost false true + 6 = 9 := by
  decide +kernel

/-- Occupancies never change. Each separate end can start in the
phase its own rim requires. Matching both phases on one odd board
would require extra information beyond disjoint numerical bounds. -/
theorem arithmetic :
    9 + 27*3 + 9 = 99 ∧ 3*315+99 ≤ 2*(29*18)+2 ∧
    3*311 + 113 = 2*(29*18)+2 := by
  decide

end Strip.LocalObstruction
