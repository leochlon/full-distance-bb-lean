import PauliBridge.CouplingCore

namespace PauliBridge.Coupling
noncomputable section
open Concrete

@[ext] theorem State.ext {n : Nat} {a b : State n}
    (density : a.density = b.density) (record : a.record = b.record)
    (detectors : a.detectors = b.detectors) (observables : a.observables = b.observables) : a = b := by
  cases a; cases b; simp_all

/-- Every supported physical operation obeys the actual executable packed
    frame update. This includes full-register quantum channels, Born branches,
    classical record overwrite, detector parity and arbitrary whole Pauli
    alternatives. The only structural restriction is distinct CNOT wires. -/
theorem step_coupling {n : Nat} (fs : List Fault) (s : Frame) (v : State n)
    (op : Op n) (m : Bool) :
    step fs m (withFrame s v) op =
      withFrame (Concrete.step fs s op.frameOp)
        (step [] (Bool.xor m (outcomeFlip s op)) v op) := by
  cases op with
  | cx c t h =>
      apply State.ext
      · change Register.cnot c t (conjugate s v.density) =
          Register.pauli (bits (Concrete.flip s.x t.val (s.x.testBit c.val)))
            (bits (Concrete.flip s.z c.val (s.z.testBit t.val)))
            (Register.cnot c t v.density)
        rw [conjugate, Register.cnot_pauli c t h, bits_flip, bits_flip]
        rfl
      · rfl
      · rfl
      · rfl
  | resetZ q =>
      apply State.ext
      · change Register.resetZ q (conjugate s v.density) =
          Register.pauli (bits (clear s.x q.val)) (bits (clear s.z q.val))
            (Register.resetZ q v.density)
        rw [conjugate, Register.resetZ_pauli, bits_clear, bits_clear]
      · rfl
      · rfl
      · rfl
  | resetX q =>
      apply State.ext
      · change Register.resetX q (conjugate s v.density) =
          Register.pauli (bits (clear s.x q.val)) (bits (clear s.z q.val))
            (Register.resetX q v.density)
        rw [conjugate, Register.resetX_pauli, bits_clear, bits_clear]
      · rfl
      · rfl
      · rfl
  | mz q r =>
      apply State.ext
      · exact Register.projectZ_pauli q m (bits s.x) (bits s.z) v.density
      · exact overwrite_coupled v.record s.record r m (s.x.testBit q.val)
      · rfl
      · rfl
  | mx q r =>
      apply State.ext
      · exact Register.projectX_pauli q m (bits s.x) (bits s.z) v.density
      · exact overwrite_coupled v.record s.record r m (s.z.testBit q.val)
      · rfl
      · rfl
  | det d rs =>
      apply State.ext
      · rfl
      · rfl
      · change Concrete.flip (v.detectors ^^^ s.detectors) d (parity (v.record ^^^ s.record) rs) =
          Concrete.flip v.detectors d (parity v.record rs) ^^^
            Concrete.flip s.detectors d (parity s.record rs)
        rw [Linear.parity_xor, Linear.flip_xor]
      · rfl
  | obs o rs =>
      apply State.ext
      · rfl
      · rfl
      · rfl
      · change Concrete.flip (v.observables ^^^ s.observables) o (parity (v.record ^^^ s.record) rs) =
          Concrete.flip v.observables o (parity v.record rs) ^^^
            Concrete.flip s.observables o (parity s.record rs)
        rw [Linear.parity_xor, Linear.flip_xor]
  | noise loc kind q t =>
      apply State.ext
      · change conjugate (inject Linear.zero q.val t.val (choice fs loc) (kind == 3))
          (conjugate s v.density) =
          conjugate (inject s q.val t.val (choice fs loc) (kind == 3))
            (conjugate (inject Linear.zero q.val t.val 0 (kind == 3)) v.density)
        rw [inject_noop, conjugate_zero, conjugate_inject]
      · rfl
      · rfl
      · rfl
  | tick => rfl

#print axioms step_coupling
end
end PauliBridge.Coupling
