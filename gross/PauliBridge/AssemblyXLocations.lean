import PauliBridge.AssemblyX
namespace PauliBridge.AssemblyX
open PauliBridge.Dual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- The computed responses contain every location exactly once, in source order. -/
theorem locations : responses.map LocalResponse.location = List.range 21888 := by rfl

theorem distinct : (responses.map LocalResponse.location).Nodup := by
  rw [locations]
  exact List.nodup_range

#print axioms locations
#print axioms distinct
end PauliBridge.AssemblyX
