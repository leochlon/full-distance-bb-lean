import PauliBridge.CouplingReferenceCore

namespace PauliBridge.Coupling
noncomputable section

/-- A checked backwards observable step transports an actual matrix
    stabilizer constraint through every ideal instrument branch. -/
theorem reference_step_sound (w : Dual.Response Q R) (op : ReferenceOp Q R)
    (hg : referenceGood w op) (m : Bool) (v : State Q)
    (hv : FlowInvariant (Dual.pull w op.toDual) v) :
    FlowInvariant w (step [] m v op.physical) := by
  intro χ
  rw [classical_pull, BitReader.add]
  cases op with
  | cx c t h =>
      have hi := hv χ
      simp only [ReferenceOp.toDual, Dual.pull, flowX_cx, flowZ_cx] at hi
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.zero, Bool.xor_false, step] using
        (calc
          Register.leftPauli (flowX χ w) (flowZ χ w) (Register.cnot c t v.density) =
              Register.cnot c t (Register.leftPauli
                (Register.cnotBits c t (flowX χ w)) (Register.cnotBits t c (flowZ χ w)) v.density) :=
            Register.leftPauli_cnot c t h _ _ _
          _ = Register.cnot c t (Register.scale (Register.sign (χ (classicalEffect (Dual.pullCX w c t) v))) v.density) := by rw [hi]
          _ = Register.scale (Register.sign (χ (classicalEffect (Dual.pullCX w c t) v)))
                (Register.cnot c t v.density) := Register.cnot_scale _ _ _ _)
  | resetZ q =>
      have hx : flowX χ w q = false := by
        change χ (w.z q) = false
        rw [show w.z q = 0 from hg, BitReader.zero]
      have hi := hv χ
      simp only [ReferenceOp.toDual, Dual.pull, flowX_reset, flowZ_reset] at hi
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.zero, Bool.xor_false, step] using
        (calc
          Register.leftPauli (flowX χ w) (flowZ χ w) (Register.resetZ q v.density) =
              Register.resetZ q (Register.leftPauli
                (Register.clearWire q (flowX χ w)) (Register.clearWire q (flowZ χ w)) v.density) :=
            Register.leftPauli_resetZ q _ _ hx _
          _ = Register.resetZ q (Register.scale (Register.sign (χ (classicalEffect (Dual.pullReset w q) v))) v.density) := by rw [hi]
          _ = Register.scale (Register.sign (χ (classicalEffect (Dual.pullReset w q) v)))
                (Register.resetZ q v.density) := Register.resetZ_scale _ _ _)
  | resetX q =>
      have hz : flowZ χ w q = false := by
        change χ (w.x q) = false
        rw [show w.x q = 0 from hg, BitReader.zero]
      have hi := hv χ
      simp only [ReferenceOp.toDual, Dual.pull, flowX_reset, flowZ_reset] at hi
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.zero, Bool.xor_false, step] using
        (calc
          Register.leftPauli (flowX χ w) (flowZ χ w) (Register.resetX q v.density) =
              Register.resetX q (Register.leftPauli
                (Register.clearWire q (flowX χ w)) (Register.clearWire q (flowZ χ w)) v.density) :=
            Register.leftPauli_resetX q _ _ hz _
          _ = Register.resetX q (Register.scale (Register.sign (χ (classicalEffect (Dual.pullReset w q) v))) v.density) := by rw [hi]
          _ = Register.scale (Register.sign (χ (classicalEffect (Dual.pullReset w q) v)))
                (Register.resetX q v.density) := Register.resetX_scale _ _ _)
  | mz q r =>
      have hx : flowX χ w q = false := by
        change χ (w.z q) = false
        rw [show w.z q = 0 from hg, BitReader.zero]
      have hi := hv χ
      simp only [ReferenceOp.toDual, Dual.pull, flowX_mz, flowZ_mz] at hi
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.select, step] using
        (calc
          Register.leftPauli (flowX χ w) (flowZ χ w) (Register.projectZ q m v.density) =
              Register.scale (Register.sign (χ (w.record r) && m))
                (Register.projectZ q m (Register.leftPauli (flowX χ w)
                  (Register.flipWire q (flowZ χ w) (χ (w.record r))) v.density)) :=
            Register.leftPauli_projectZ q _ _ hx _ _ _
          _ = Register.scale (Register.sign (χ (w.record r) && m))
                (Register.projectZ q m (Register.scale
                  (Register.sign (χ (classicalEffect (Dual.pullMZ w q r) v))) v.density)) := by rw [hi]
          _ = Register.scale (Register.sign (Bool.xor (χ (classicalEffect (Dual.pullMZ w q r) v))
                (m && χ (w.record r)))) (Register.projectZ q m v.density) := by
            rw [Register.projectZ_scale, Register.scale_scale, Register.sign_xor]
            congr 1
            rw [Bool.and_comm]
            exact mul_comm _ _)
  | mx q r =>
      have hz : flowZ χ w q = false := by
        change χ (w.x q) = false
        rw [show w.x q = 0 from hg, BitReader.zero]
      have hi := hv χ
      simp only [ReferenceOp.toDual, Dual.pull, flowX_mx, flowZ_mx] at hi
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.select, step] using
        (calc
          Register.leftPauli (flowX χ w) (flowZ χ w) (Register.projectX q m v.density) =
              Register.scale (Register.sign (χ (w.record r) && m))
                (Register.projectX q m (Register.leftPauli
                  (Register.flipWire q (flowX χ w) (χ (w.record r))) (flowZ χ w) v.density)) :=
            Register.leftPauli_projectX q _ _ hz _ _ _
          _ = Register.scale (Register.sign (χ (w.record r) && m))
                (Register.projectX q m (Register.scale
                  (Register.sign (χ (classicalEffect (Dual.pullMX w q r) v))) v.density)) := by rw [hi]
          _ = Register.scale (Register.sign (Bool.xor (χ (classicalEffect (Dual.pullMX w q r) v))
                (m && χ (w.record r)))) (Register.projectX q m v.density) := by
            rw [Register.projectX_scale, Register.scale_scale, Register.sign_xor]
            congr 1
            rw [Bool.and_comm]
            exact mul_comm _ _)
  | det d rs =>
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.zero, Bool.xor_false, step, flowX_records, flowZ_records] using hv χ
  | obs o rs =>
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.zero, Bool.xor_false, step, flowX_records, flowZ_records] using hv χ
  | noise loc kind q t =>
      simpa [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        step, Concrete.choice, inject_noop, conjugate_zero] using hv χ
  | tick =>
      simpa only [ReferenceOp.toDual, ReferenceOp.physical, Dual.pull, branchKick,
        BitReader.zero, Bool.xor_false, step] using hv χ

#print axioms reference_step_sound
end
end PauliBridge.Coupling
