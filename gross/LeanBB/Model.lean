import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanBB

/-- Finite, unit-cost detector error model. Each column is (detectors, logical observables). -/
structure FaultModel where
  faultCount : Nat
  column : Nat → Nat × Nat
  detectorCount : Nat
  observableCount : Nat

def totalEffect (m : FaultModel) (faults : List Nat) : Nat × Nat :=
  faults.foldl (fun s i =>
    let c := m.column i
    (s.1 ^^^ c.1, s.2 ^^^ c.2)) (0, 0)

def ValidFaults (m : FaultModel) (faults : List Nat) : Prop :=
  ∀ i ∈ faults, i < m.faultCount

def UndetectedLogicalFailure (m : FaultModel) (faults : List Nat) : Prop :=
  ValidFaults m faults ∧ (totalEffect m faults).1 = 0 ∧ (totalEffect m faults).2 ≠ 0

def DistanceAtLeast (m : FaultModel) (d : Nat) : Prop :=
  ∀ faults, UndetectedLogicalFailure m faults → d ≤ faults.length

def DistanceAtMost (m : FaultModel) (d : Nat) : Prop :=
  ∃ faults, UndetectedLogicalFailure m faults ∧ faults.length ≤ d

def ExactDistance (m : FaultModel) (d : Nat) : Prop :=
  DistanceAtLeast m d ∧ DistanceAtMost m d

instance (m : FaultModel) (faults : List Nat) : Decidable (ValidFaults m faults) :=
  inferInstanceAs (Decidable (∀ i ∈ faults, i < m.faultCount))

instance (m : FaultModel) (faults : List Nat) :
    Decidable (UndetectedLogicalFailure m faults) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end LeanBB
