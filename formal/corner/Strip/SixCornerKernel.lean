import Strip.SixCorner

namespace Strip.SixCorner
open CornerCost

set_option maxHeartbeats 0
set_option maxRecDepth 65000

theorem sharp : Sharp := by
  intro x a b
  dsimp only [layout,eight,seven,Nat.reduceAdd,Nat.reduceSub,cells,axis,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

end Strip.SixCorner
