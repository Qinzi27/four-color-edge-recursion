import Strip.CornerGrid

namespace Strip.CornerSharp
open CornerCost CornerGrid

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def four (a b : Bits) : List Point → Prop
  | [] => False
  | (i,j)::ps => (b i j = true ∧ two a b ps) ∨ (a i j = true ∧ three a b ps) ∨ four a b ps

def guardFee (x a : Bits) (i j : Nat) : Prop :=
  x i j = false → x 2 j = true →
   (x i (j-1) = true ∨ x i (j+1) = true) → a i j = false

def line : List Point := axis.map (fun j => (1,j))

theorem tight (x a b : Bits) : rules x a b → (four a b cells → False) →
    eight (fun j => guardFee x a 1 j ∧ guardFee x a 3 j) ∧
    (seven (fun j => x 2 j = true → x 2 (j+1) = false) → three a b line) := by
  dsimp only [rules,eight,seven,guardFee,Nat.reduceAdd,Nat.reduceSub,cells,line,axis,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

end Strip.CornerSharp
