import Strip.PropTrace
import Strip.LowCost

namespace Strip.Sieve
open Window

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem offer (a b y w z : Row) :
    middle b y w → LowCost.cheap b y w →
    line a → stack a b → (top a ∨ rimN a) →
    line z → stack w z → (bot z ∨ rimS z) →
    runN b y ∨ runS w y ∨ side y b ∨ side y w := by
  window_proof

end Strip.Sieve
