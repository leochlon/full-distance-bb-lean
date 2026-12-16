import PauliBridge.BackwardXPart000
import PauliBridge.BackwardXPart134
import PauliBridge.BackwardZPart000
import PauliBridge.BackwardZPart134

namespace PauliBridge.SourceReferenceEndpoints
open PauliBridge.Dual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem initialX : BackwardXPart000.beforeState = PackedResponse.final 9 11 := by rfl
theorem finalX : BackwardXPart134.afterState = PackedResponse.final 9 11 := by rfl
theorem initialZ : BackwardZPart000.beforeState = PackedResponse.final 9 11 := by rfl
theorem finalZ : BackwardZPart134.afterState = PackedResponse.final 9 11 := by rfl

#print axioms initialX
#print axioms finalX
#print axioms initialZ
#print axioms finalZ
end PauliBridge.SourceReferenceEndpoints
