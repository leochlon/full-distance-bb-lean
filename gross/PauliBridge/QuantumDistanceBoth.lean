import PauliBridge.SourceQuantumCertificate
import PauliBridge.CircuitExportBoth
import PauliBridge.ReferenceX
import PauliBridge.ReferenceZ
import PauliBridge.SourceNoiseBinding

namespace PauliBridge.QuantumDistance
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem x_reference (v : Coupling.State (2^9))
    (hd : v.detectors = 0) (ho : v.observables = 0) :
    Physical.IdealReference ReferenceX.circuit v := by
  intro ms _ ht
  exact ReferenceX.ideal_outputs_zero ms v hd ho ht

theorem z_reference (v : Coupling.State (2^9))
    (hd : v.detectors = 0) (ho : v.observables = 0) :
    Physical.IdealReference ReferenceZ.circuit v := by
  intro ms _ ht
  exact ReferenceZ.ideal_outputs_zero ms v hd ho ht

/-- The result holds for any nonzero-trace input density matrix, including
    arbitrary spectators, when detector and observable accumulators start at
    zero. The circuit's actual reset bases establish its ideal reference. -/
theorem x_exact_for_input (v : Coupling.State (2^9))
    (hd : v.detectors = 0) (ho : v.observables = 0)
    (ht : Register.trace v.density ≠ 0) :
    Physical.DistanceExactly ReferenceX.circuit v 12 := by
  apply Physical.distance_exact_of_frame ReferenceX.circuit v 12 (x_reference v hd ho) ht
  rw [ReferenceX.frame_erased]
  exact CircuitExport.x_exact

theorem z_exact_for_input (v : Coupling.State (2^9))
    (hd : v.detectors = 0) (ho : v.observables = 0)
    (ht : Register.trace v.density ≠ 0) :
    Physical.DistanceExactly ReferenceZ.circuit v 12 := by
  apply Physical.distance_exact_of_frame ReferenceZ.circuit v 12 (z_reference v hd ho) ht
  rw [ReferenceZ.frame_erased]
  exact CircuitExport.z_exact

/-- Unconditional physical distance for an explicit normalized input state. -/
theorem x_exact : Physical.DistanceExactly ReferenceX.circuit
    (PhysicalSupport.zeroState (2^9)) 12 :=
  x_exact_for_input _ rfl rfl (PhysicalSupport.zeroState_nonzero _)

theorem z_exact : Physical.DistanceExactly ReferenceZ.circuit
    (PhysicalSupport.zeroState (2^9)) 12 :=
  z_exact_for_input _ rfl rfl (PhysicalSupport.zeroState_nonzero _)

theorem exact_both :
    Physical.DistanceExactly ReferenceX.circuit (PhysicalSupport.zeroState (2^9)) 12 ∧
    Physical.DistanceExactly ReferenceZ.circuit (PhysicalSupport.zeroState (2^9)) 12 :=
  ⟨x_exact, z_exact⟩

/-- The original concrete twelve-location witness is supported physically. -/
theorem x_witness :
    Physical.BranchFailure ReferenceX.circuit (PhysicalSupport.zeroState (2^9)) FullX.faults ∧
    FullX.faults.length = 12 := by
  refine ⟨?_, FullX.cost⟩
  apply (Physical.branch_failure_iff ReferenceX.circuit _
    (x_reference _ rfl rfl) (PhysicalSupport.zeroState_nonzero _) FullX.faults).mpr
  rw [ReferenceX.frame_erased]
  exact Concrete.Linear.failure_of_components _ _ FullX.admissible FullX.failure

theorem z_witness :
    Physical.BranchFailure ReferenceZ.circuit (PhysicalSupport.zeroState (2^9)) FullZ.faults ∧
    FullZ.faults.length = 12 := by
  refine ⟨?_, FullZ.cost⟩
  apply (Physical.branch_failure_iff ReferenceZ.circuit _
    (z_reference _ rfl rfl) (PhysicalSupport.zeroState_nonzero _) FullZ.faults).mpr
  rw [ReferenceZ.frame_erased]
  exact Concrete.Linear.failure_of_components _ _ FullZ.admissible FullZ.failure

/-- Bind the physical result to the exact source bytes, retaining basis,
    source wire bounds and valid nondegenerate noise probabilities. -/
theorem x_end_to_end :
    Physical.SourceDistanceExactly SourceX.inputBytes 432 ReferenceX.circuit 12 :=
  ⟨SourceX.commands, SourceX.atoms, ⟨1872, 1728, 21888⟩,
    SourceX.rendered, SourceX.lowered, ReferenceX.circuit_source_erased,
    SourceX.wires, SourceX.noise_valid, x_exact⟩

theorem z_end_to_end :
    Physical.SourceDistanceExactly SourceZ.inputBytes 432 ReferenceZ.circuit 12 :=
  ⟨SourceZ.commands, SourceZ.atoms, ⟨1872, 1728, 21888⟩,
    SourceZ.rendered, SourceZ.lowered, ReferenceZ.circuit_source_erased,
    SourceZ.wires, SourceZ.noise_valid, z_exact⟩

theorem end_to_end_both :
    Physical.SourceDistanceExactly SourceX.inputBytes 432 ReferenceX.circuit 12 ∧
    Physical.SourceDistanceExactly SourceZ.inputBytes 432 ReferenceZ.circuit 12 :=
  ⟨x_end_to_end, z_end_to_end⟩

#print axioms x_reference
#print axioms z_reference
#print axioms x_exact_for_input
#print axioms z_exact_for_input
#print axioms x_exact
#print axioms z_exact
#print axioms exact_both
#print axioms x_witness
#print axioms z_witness
#print axioms x_end_to_end
#print axioms z_end_to_end
#print axioms end_to_end_both
end
end PauliBridge.QuantumDistance
