import Strip.SevenCorner

namespace Strip.SevenCorner
open CornerCost SixCorner

set_option maxHeartbeats 0
set_option maxRecDepth 65000

theorem low : Low := by
  intro x a b
  dsimp only [rules,eleven,nine,eight,seven,forkFree,Nat.reduceAdd,Nat.reduceSub,tall,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

theorem edge : Edge := by
  intro x a b
  dsimp only [rules,nine,eight,seven,forkFree,Nat.reduceAdd,Nat.reduceSub,short,axis,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

theorem align : Align := by
  intro x a b
  dsimp only [rules,nine,eight,seven,forkFree,Nat.reduceAdd,Nat.reduceSub,short,axis,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

end Strip.SevenCorner
