import PauliBridge.CouplingReferenceAPI
import PauliBridge.RegisterScale

namespace PauliBridge.Coupling
open LeanBB
noncomputable section

/-- An arbitrary output-bit character of the XOR effect group. -/
structure BitReader where
  toFun : Effect → Bool
  map_zero : toFun 0 = false
  map_add : ∀ a b, toFun (a+b) = Bool.xor (toFun a) (toFun b)

instance : CoeFun BitReader (fun _ => Effect → Bool) := ⟨BitReader.toFun⟩
@[simp] theorem BitReader.zero (χ : BitReader) : χ 0 = false := χ.map_zero
@[simp] theorem BitReader.add (χ : BitReader) (a b : Effect) :
    χ (a+b) = Bool.xor (χ a) (χ b) := χ.map_add a b
@[simp] theorem BitReader.select (χ : BitReader) (b : Bool) (e : Effect) :
    χ (Dual.select b e) = (b && χ e) := by cases b <;> simp [Dual.select]

def detectorBit (i : Nat) : BitReader where
  toFun e := (e.1 : Nat).testBit i
  map_zero := by simp
  map_add a b := Nat.testBit_xor a.1 b.1 i

def observableBit (i : Nat) : BitReader where
  toFun e := (e.2 : Nat).testBit i
  map_zero := by simp
  map_add a b := Nat.testBit_xor a.2 b.2 i

def readMask (χ : BitReader) (w : Fin n → Effect) : Register.Bits (Fin n) := fun q => χ (w q)

theorem readMask_addAt (χ : BitReader) (w : Fin n → Effect) (q : Fin n) (e : Effect) :
    readMask χ (Dual.addAt w q e) = Register.flipWire q (readMask χ w) (χ e) := by
  funext i
  by_cases h : i = q
  · subst i; simp [readMask, Dual.addAt, Dual.single, Register.flipWire]
  · simp [readMask, Dual.addAt, Dual.single, Register.flipWire, h]

theorem readMask_clear (χ : BitReader) (w : Fin n → Effect) (q : Fin n) :
    readMask χ (Dual.addAt w q (w q)) = Register.clearWire q (readMask χ w) := by
  rw [readMask_addAt]
  simp [Register.flipWire, Register.clearWire, readMask]

def flowX (χ : BitReader) (w : Dual.Response Q R) : Register.Bits (Fin Q) := readMask χ w.z
def flowZ (χ : BitReader) (w : Dual.Response Q R) : Register.Bits (Fin Q) := readMask χ w.x

@[simp] theorem flowX_cx (χ : BitReader) (w : Dual.Response Q R) (c t : Fin Q) :
    flowX χ (Dual.pullCX w c t) = Register.cnotBits c t (flowX χ w) := by
  exact readMask_addAt χ w.z t (w.z c)
@[simp] theorem flowZ_cx (χ : BitReader) (w : Dual.Response Q R) (c t : Fin Q) :
    flowZ χ (Dual.pullCX w c t) = Register.cnotBits t c (flowZ χ w) := by
  exact readMask_addAt χ w.x c (w.x t)
@[simp] theorem flowX_reset (χ : BitReader) (w : Dual.Response Q R) (q : Fin Q) :
    flowX χ (Dual.pullReset w q) = Register.clearWire q (flowX χ w) :=
  readMask_clear χ w.z q
@[simp] theorem flowZ_reset (χ : BitReader) (w : Dual.Response Q R) (q : Fin Q) :
    flowZ χ (Dual.pullReset w q) = Register.clearWire q (flowZ χ w) :=
  readMask_clear χ w.x q
@[simp] theorem flowX_mz (χ : BitReader) (w : Dual.Response Q R) (q : Fin Q) (r : Fin R) :
    flowX χ (Dual.pullMZ w q r) = flowX χ w := rfl
@[simp] theorem flowZ_mz (χ : BitReader) (w : Dual.Response Q R) (q : Fin Q) (r : Fin R) :
    flowZ χ (Dual.pullMZ w q r) = Register.flipWire q (flowZ χ w) (χ (w.record r)) :=
  readMask_addAt χ w.x q (w.record r)
@[simp] theorem flowX_mx (χ : BitReader) (w : Dual.Response Q R) (q : Fin Q) (r : Fin R) :
    flowX χ (Dual.pullMX w q r) = Register.flipWire q (flowX χ w) (χ (w.record r)) :=
  readMask_addAt χ w.z q (w.record r)
@[simp] theorem flowZ_mx (χ : BitReader) (w : Dual.Response Q R) (q : Fin Q) (r : Fin R) :
    flowZ χ (Dual.pullMX w q r) = flowZ χ w := rfl
@[simp] theorem flowX_records (χ : BitReader) (w : Dual.Response Q R) (rs : List (Fin R)) (e : Effect) :
    flowX χ (Dual.pullRecords w rs e) = flowX χ w := rfl
@[simp] theorem flowZ_records (χ : BitReader) (w : Dual.Response Q R) (rs : List (Fin R)) (e : Effect) :
    flowZ χ (Dual.pullRecords w rs e) = flowZ χ w := rfl

/-- The classical part of the backwards observable. The unbounded output
    fields are retained exactly; record bounds are explicit in the table. -/
def classicalEffect (w : Dual.Response Q R) (v : State Q) : Effect :=
  ((v.detectors, v.observables) : Effect) + Dual.dot w.record v.record

def branchKick (w : Dual.Response Q R) (m : Bool) : ReferenceOp Q R → Effect
  | .mz _ r | .mx _ r => Dual.select m (w.record r)
  | _ => 0

theorem classical_pull (w : Dual.Response Q R) (op : ReferenceOp Q R) (m : Bool) (v : State Q) :
    classicalEffect w (step [] m v op.physical) =
      classicalEffect (Dual.pull w op.toDual) v + branchKick w m op := by
  cases op with
  | cx c t h => simp [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
      Dual.pull, Dual.pullCX, branchKick]
  | resetZ q => simp [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
      Dual.pull, Dual.pullReset, branchKick]
  | resetX q => simp [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
      Dual.pull, Dual.pullReset, branchKick]
  | mz q r =>
      simp only [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
        Dual.pull, Dual.pullMZ, branchKick, overwrite, Dual.dot_flip, Dual.dot_clear, Dual.dot_addAt]
      abel
  | mx q r =>
      simp only [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
        Dual.pull, Dual.pullMX, branchKick, overwrite, Dual.dot_flip, Dual.dot_clear, Dual.dot_addAt]
      abel
  | det d rs =>
      simp only [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
        Dual.pull, Dual.pullRecords, branchKick, add_zero, Dual.dot_addMany]
      have h := Dual.output_det
        (Concrete.Frame.mk 0 0 v.record v.detectors v.observables) d
        (Concrete.parity v.record (rs.map Fin.val))
      change ((Concrete.flip v.detectors d (Concrete.parity v.record (rs.map Fin.val)), v.observables) : Effect) =
        ((v.detectors, v.observables) : Effect) + Dual.select (Concrete.parity v.record (rs.map Fin.val)) (Dual.detBasis d) at h
      rw [h]
      abel
  | obs o rs =>
      simp only [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
        Dual.pull, Dual.pullRecords, branchKick, add_zero, Dual.dot_addMany]
      have h := Dual.output_obs
        (Concrete.Frame.mk 0 0 v.record v.detectors v.observables) o
        (Concrete.parity v.record (rs.map Fin.val))
      change ((v.detectors, Concrete.flip v.observables o (Concrete.parity v.record (rs.map Fin.val))) : Effect) =
        ((v.detectors, v.observables) : Effect) + Dual.select (Concrete.parity v.record (rs.map Fin.val)) (Dual.obsBasis o) at h
      rw [h]
      abel
  | noise loc kind q t => simp [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
      Dual.pull, branchKick]
  | tick => simp [classicalEffect, step, ReferenceOp.physical, ReferenceOp.toDual,
      Dual.pull, branchKick]

/-- Simultaneous stabilizer constraints for every detector/logical output bit.
    This is an equation on actual branch matrices, not a quantum-adequacy
    premise or an interpretation of a relative frame as a physical state. -/
def FlowInvariant (w : Dual.Response Q R) (v : State Q) : Prop :=
  ∀ χ : BitReader,
    Register.leftPauli (flowX χ w) (flowZ χ w) v.density =
      Register.scale (Register.sign (χ (classicalEffect w v))) v.density

#print axioms readMask_addAt
#print axioms classical_pull
end
end PauliBridge.Coupling
