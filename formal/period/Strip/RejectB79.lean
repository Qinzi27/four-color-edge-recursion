import Strip.WindowProof

namespace Strip.MaskCut
open MaskWindow
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rejectB79 : Reject B 7 9 := by
  intro X d C P L H V v m r allowed
  reject_heavy 7 9

end Strip.MaskCut
