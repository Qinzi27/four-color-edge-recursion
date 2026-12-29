import Strip.CrossRules

/-!
# The corner alternatives for a central crossing

CaDiCaL proposes propagation hints. The result is checked as an ordinary
proof term, with no assumption on the search or the generated trace.
-/
namespace Strip.CrossWindow
open CornerCost SixWindow ForkWindow
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem balanced (x a b : Bits) : data x a b →
    sevenPaid a b west ∨ sevenPaid a b east ∨ two a b middle := by
  dsimp only [data,all18,all17,all14,all11,eight,seven,side,prohibit,crosses,Nat.reduceAdd,
    Nat.reduceSub,west,east,middle,cells,axis,xs,List.flatMap_cons,List.flatMap_nil,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append]
  window_proof

end Strip.CrossWindow
