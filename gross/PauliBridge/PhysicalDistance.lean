import PauliBridge.PhysicalSupport
import PauliBridge.FrameDistance

namespace PauliBridge.Physical
noncomputable section

/-- The actual noiseless circuit has zero detector and logical readouts on
    every branch of nonzero Born weight. Concrete certificates discharge this
    property; it is not an assumed quantum-to-frame refinement. -/
def IdealReference {n : Nat} (ops : List (Coupling.Op n)) (v : Coupling.State n) : Prop :=
  ∀ ms : List Bool, ms.length = ops.length →
    Register.trace (Coupling.run [] ops ms v).density ≠ 0 →
    (Coupling.run [] ops ms v).detectors = 0 ∧
      (Coupling.run [] ops ms v).observables = 0

/-- A valid set of physical fault locations admits an actual nonzero branch
    with no triggered detector and a nonzero logical readout. Fault cost is
    the number of distinct locations, including whole two-qubit Paulis. -/
def BranchFailure {n : Nat} (ops : List (Coupling.Op n)) (v : Coupling.State n)
    (fs : List Concrete.Fault) : Prop :=
  Concrete.valid (ops.map Coupling.Op.frameOp) fs ∧
    ∃ ms : List Bool, ms.length = ops.length ∧
      Register.trace (Coupling.run fs ops ms v).density ≠ 0 ∧
      (Coupling.run fs ops ms v).detectors = 0 ∧
      (Coupling.run fs ops ms v).observables ≠ 0

def DistanceExactly {n : Nat} (ops : List (Coupling.Op n)) (v : Coupling.State n)
    (d : Nat) : Prop :=
  (∀ fs, BranchFailure ops v fs → d ≤ fs.length) ∧
    ∃ fs, BranchFailure ops v fs ∧ fs.length = d

theorem paired_weight {n : Nat} (fs : List Concrete.Fault)
    (ops : List (Coupling.Op n)) (v : Coupling.State n) (ms : List Bool) :
    Register.trace (Coupling.run fs ops ms v).density =
      Register.trace (Coupling.run [] ops
        (Coupling.relabel fs Concrete.Linear.zero ops ms) v).density := by
  simpa only [Coupling.withFrame_zero] using
    Coupling.born_weight_coupling fs Concrete.Linear.zero v ops ms

/-- Reference soundness identifies the actual readouts on every supported
    faulty branch with the concrete relative-frame interpreter's readouts. -/
theorem outputs_equal_frame {n : Nat} (ops : List (Coupling.Op n))
    (v : Coupling.State n) (reference : IdealReference ops v)
    (fs : List Concrete.Fault) (ms : List Bool)
    (ht : Register.trace (Coupling.run fs ops ms v).density ≠ 0) :
    (Coupling.run fs ops ms v).detectors =
        (Concrete.run fs (ops.map Coupling.Op.frameOp) Concrete.Linear.zero).detectors ∧
      (Coupling.run fs ops ms v).observables =
        (Concrete.run fs (ops.map Coupling.Op.frameOp) Concrete.Linear.zero).observables := by
  have hi : Register.trace (Coupling.run [] ops
      (Coupling.relabel fs Concrete.Linear.zero ops ms) v).density ≠ 0 := by
    rw [← paired_weight fs ops v ms]
    exact ht
  obtain ⟨hd, ho⟩ := reference _ (Coupling.relabel_length fs Concrete.Linear.zero ops ms) hi
  constructor
  · rw [Coupling.detector_difference fs v ops ms, hd, Nat.zero_xor]
  · rw [Coupling.observable_difference fs v ops ms, ho, Nat.zero_xor]

/-- Both directions include branch support. In particular, the upper-bound
    witness is not allowed to rely on an impossible measurement branch. -/
theorem branch_failure_iff {n : Nat} (ops : List (Coupling.Op n))
    (v : Coupling.State n) (reference : IdealReference ops v)
    (initial : Register.trace v.density ≠ 0) (fs : List Concrete.Fault) :
    BranchFailure ops v fs ↔
      Concrete.Linear.PhysicalFailure (ops.map Coupling.Op.frameOp) fs := by
  constructor
  · rintro ⟨hv, ms, hlen, ht, hd, ho⟩
    obtain ⟨hed, heo⟩ := outputs_equal_frame ops v reference fs ms ht
    refine ⟨hv, ?_, ?_⟩
    · change (Concrete.run fs (ops.map Coupling.Op.frameOp) Concrete.Linear.zero).detectors = 0
      rw [← hed]
      exact hd
    · change (Concrete.run fs (ops.map Coupling.Op.frameOp) Concrete.Linear.zero).observables ≠ 0
      rw [← heo]
      exact ho
  · rintro ⟨hv, hd, ho⟩
    obtain ⟨ms, hlen, ht⟩ := PhysicalSupport.nonzero_branch fs ops v initial
    obtain ⟨hed, heo⟩ := outputs_equal_frame ops v reference fs ms ht
    refine ⟨hv, ms, hlen, ht, ?_, ?_⟩
    · exact hed.trans hd
    · rw [heo]
      exact ho

/-- Lift the certified minimum and an actual attaining fault set to the
    full-register density-matrix execution, with every premise explicit. -/
theorem distance_exact_of_frame {n : Nat} (ops : List (Coupling.Op n))
    (v : Coupling.State n) (d : Nat) (reference : IdealReference ops v)
    (initial : Register.trace v.density ≠ 0)
    (frame : Concrete.Linear.FrameDistanceExactly (ops.map Coupling.Op.frameOp) d) :
    DistanceExactly ops v d := by
  constructor
  · intro fs hf
    exact frame.1 fs ((branch_failure_iff ops v reference initial fs).mp hf)
  · obtain ⟨fs, hf, cost⟩ := frame.2
    exact ⟨fs, (branch_failure_iff ops v reference initial fs).mpr hf, cost⟩

#print axioms paired_weight
#print axioms outputs_equal_frame
#print axioms branch_failure_iff
#print axioms distance_exact_of_frame
end
end PauliBridge.Physical
