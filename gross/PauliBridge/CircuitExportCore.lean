import PauliBridge.FrameDistance
import PauliBridge.ResponseExportComplete
namespace PauliBridge.Concrete.Linear
open LeanBB

theorem frame_exact_of_projected_export (ops : List Op) (dst : FaultModel) (d : Nat)
    (ex : ProjectedFaultExport ops dst) (lower : DistanceAtLeast dst d)
    (upper : ∃ fs, PhysicalFailure ops fs ∧ fs.length = d) :
    FrameDistanceExactly ops d :=
  ⟨lower_of_projected_export ops dst d ex lower, upper⟩

#print axioms frame_exact_of_projected_export
end PauliBridge.Concrete.Linear
