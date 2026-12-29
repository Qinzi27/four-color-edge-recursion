import Strip.WindowProof

namespace Strip.MaskCut
open MaskWindow
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rejectB610 : Reject B 6 10 := by
  intro X d C P L H V v m r allowed
  reject_heavy 6 10

end Strip.MaskCut
