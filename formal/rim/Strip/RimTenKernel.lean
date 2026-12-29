import Strip.RimTen
namespace Strip.RimTen
open CornerCost CornerGrid CornerSharp FeeWords Grid Prune RowLedger Incidence EndTen

set_option maxHeartbeats 0
set_option maxRecDepth 65000

theorem sharp : Sharp := by
  intro x a b
  dsimp only [EndTen.layout,flat,noTurn,columns,pairs,ten,nine,eight,seven,Nat.reduceAdd,
    Nat.reduceSub,budget,straight,allRows,part,west,east,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  window_proof

end Strip.RimTen
