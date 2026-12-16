import PauliBridge.CouplingStep

namespace PauliBridge.Coupling
noncomputable section
open Concrete

/-- Execute an unnormalized branch. One bit is provided per operation; bits at
    non-measurement operations are ignored. Missing bits default to false. -/
def run {n : Nat} (fs : List Fault) : List (Op n) → List Bool → State n → State n
  | [], _, v => v
  | op :: ops, ms, v => run fs ops ms.tail (step fs (ms.headD false) v op)

/-- Relabel only measurement outcomes, using the relative frame computed by
    the actual packed interpreter. This trajectory is independent of outcomes. -/
def relabel {n : Nat} (fs : List Fault) (s : Frame) : List (Op n) → List Bool → List Bool
  | [], _ => []
  | op :: ops, ms => Bool.xor (ms.headD false) (outcomeFlip s op) ::
      relabel fs (Concrete.step fs s op.frameOp) ops ms.tail

theorem relabel_length {n : Nat} (fs : List Fault) (s : Frame)
    (ops : List (Op n)) (ms : List Bool) : (relabel fs s ops ms).length = ops.length := by
  induction ops generalizing s ms with
  | nil => rfl
  | cons op ops ih => simp only [relabel, List.length_cons, ih]

/-- The paired branch map is a bijection on fixed-length outcome strings. -/
theorem relabel_involutive {n : Nat} (fs : List Fault) (s : Frame)
    (ops : List (Op n)) (ms : List Bool) (h : ms.length = ops.length) :
    relabel fs s ops (relabel fs s ops ms) = ms := by
  induction ops generalizing s ms with
  | nil =>
      have hm : ms = [] := List.eq_nil_of_length_eq_zero h
      subst ms; rfl
  | cons op ops ih =>
      cases ms with
      | nil => simp at h
      | cons m ms =>
          simp only [List.length_cons, Nat.add_left_inj] at h
          simp only [relabel, List.headD_cons, List.tail_cons]
          rw [ih _ _ h]
          have hm : Bool.xor (Bool.xor m (outcomeFlip s op)) (outcomeFlip s op) = m := by
            cases m <;> cases outcomeFlip s op <;> rfl
          rw [hm]

/-- Whole-circuit quantum/classical coupling with no assumed refinement or
    adequacy predicate. The outgoing relative state is Concrete.run itself. -/
theorem run_coupling {n : Nat} (fs : List Fault) (s : Frame) (v : State n)
    (ops : List (Op n)) (ms : List Bool) :
    run fs ops ms (withFrame s v) =
      withFrame (Concrete.run fs (ops.map Op.frameOp) s)
        (run [] ops (relabel fs s ops ms) v) := by
  induction ops generalizing s v ms with
  | nil => rfl
  | cons op ops ih =>
      change run fs ops ms.tail (step fs (ms.headD false) (withFrame s v) op) =
        withFrame (Concrete.run fs (ops.map Op.frameOp) (Concrete.step fs s op.frameOp))
          (run [] ops (relabel fs (Concrete.step fs s op.frameOp) ops ms.tail)
            (step [] (Bool.xor (ms.headD false) (outcomeFlip s op)) v op))
      rw [step_coupling]
      exact ih _ _ _

/-- Every corresponding noisy and ideal branch has exactly the same Born
    weight. This includes zero-probability branches and arbitrary entangled
    input matrices, without a normalization assumption. -/
theorem born_weight_coupling {n : Nat} (fs : List Fault) (s : Frame) (v : State n)
    (ops : List (Op n)) (ms : List Bool) :
    Register.trace (run fs ops ms (withFrame s v)).density =
      Register.trace (run [] ops (relabel fs s ops ms) v).density := by
  have h := congrArg (fun w : State n => Register.trace w.density)
    (run_coupling fs s v ops ms)
  simpa only [withFrame, conjugate, Register.trace_pauli] using h

/-- Direct coupling when noisy and ideal runs start from the same physical
    state and classical memory. -/
theorem run_from_same_state {n : Nat} (fs : List Fault) (v : State n)
    (ops : List (Op n)) (ms : List Bool) :
    run fs ops ms v =
      withFrame (Concrete.run fs (ops.map Op.frameOp) Linear.zero)
        (run [] ops (relabel fs Linear.zero ops ms) v) := by
  simpa only [withFrame_zero] using run_coupling fs Linear.zero v ops ms

theorem detector_difference {n : Nat} (fs : List Fault) (v : State n)
    (ops : List (Op n)) (ms : List Bool) :
    (run fs ops ms v).detectors =
      (run [] ops (relabel fs Linear.zero ops ms) v).detectors ^^^
        (Concrete.run fs (ops.map Op.frameOp) Linear.zero).detectors := by
  exact congrArg State.detectors (run_from_same_state fs v ops ms)

theorem observable_difference {n : Nat} (fs : List Fault) (v : State n)
    (ops : List (Op n)) (ms : List Bool) :
    (run fs ops ms v).observables =
      (run [] ops (relabel fs Linear.zero ops ms) v).observables ^^^
        (Concrete.run fs (ops.map Op.frameOp) Linear.zero).observables := by
  exact congrArg State.observables (run_from_same_state fs v ops ms)

#print axioms relabel_involutive
#print axioms run_coupling
#print axioms born_weight_coupling
#print axioms detector_difference
#print axioms observable_difference
end
end PauliBridge.Coupling
