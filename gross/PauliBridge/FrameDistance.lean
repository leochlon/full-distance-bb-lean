import PauliBridge.PackedTransfer
namespace PauliBridge.Concrete.Linear
open LeanBB

def FrameDistanceExactly (ops : List Op) (d : Nat) : Prop :=
  (∀ fs, PhysicalFailure ops fs → d ≤ fs.length) ∧
    ∃ fs, PhysicalFailure ops fs ∧ fs.length = d

/-- Discharge definitional conversions before specializing to a large circuit.
    This avoids reducing an entire packed execution during elaboration. -/
theorem failure_of_components (ops : List Op) (fs : List Fault)
    (hv : valid ops fs)
    (hf : (run fs ops ⟨0,0,0,0,0⟩).detectors = 0 ∧
      (run fs ops ⟨0,0,0,0,0⟩).observables ≠ 0) : PhysicalFailure ops fs :=
  ⟨hv, hf⟩

theorem frame_exact_of_export (ops : List Op) (dst : FaultModel) (d : Nat)
    (ex : ExactFaultExport ops dst) (lower : DistanceAtLeast dst d)
    (upper : ∃ fs, PhysicalFailure ops fs ∧ fs.length = d) :
    FrameDistanceExactly ops d :=
  ⟨lower_of_export ops dst d ex lower, upper⟩

#print axioms failure_of_components
#print axioms frame_exact_of_export
end PauliBridge.Concrete.Linear
