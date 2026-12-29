import Strip.WindowProof

namespace Strip.MaskCut
open MaskWindow
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rejectB88 : Reject B 8 8 := by
  intro X d C P L H V v m r allowed
  reject_heavy 8 8

end Strip.MaskCut
