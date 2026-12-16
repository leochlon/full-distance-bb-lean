import PauliBridge.CircuitExportX
import PauliBridge.CircuitExportZ
import PauliBridge.CircuitExportCore
import PauliBridge.ReducedTargets

namespace PauliBridge.CircuitExport
open Concrete.Linear
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact distance for the concrete relative Pauli-frame interpreter.
    This does not assert the remaining global physical quantum coupling. -/
theorem x_exact : FrameDistanceExactly FullX.circuit 12 :=
  frame_exact_of_projected_export _ _ 12 CircuitExportX.projected ReducedTargets.x_lower
    ⟨FullX.faults, failure_of_components _ _ FullX.admissible FullX.failure, FullX.cost⟩

theorem z_exact : FrameDistanceExactly FullZ.circuit 12 :=
  frame_exact_of_projected_export _ _ 12 CircuitExportZ.projected ReducedTargets.z_lower
    ⟨FullZ.faults, failure_of_components _ _ FullZ.admissible FullZ.failure, FullZ.cost⟩

theorem exact_both : FrameDistanceExactly FullX.circuit 12 ∧ FrameDistanceExactly FullZ.circuit 12 :=
  ⟨x_exact, z_exact⟩

#print axioms x_exact
#print axioms z_exact
#print axioms exact_both
end PauliBridge.CircuitExport
