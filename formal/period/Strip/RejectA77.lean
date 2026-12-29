import Strip.WindowProof

namespace Strip.MaskCut
open MaskWindow
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rejectA77 : Reject A 7 7 := by
  intro X d C P L H V v m r allowed
  reject_light 7 7

end Strip.MaskCut
