import PauliBridge.RegisterActions
import PauliBridge.RegisterCNOT
import PauliBridge.PackedLinearity
import PauliBridge.SourceAST

namespace PauliBridge.Coupling
set_option linter.unusedSectionVars false
noncomputable section

open Concrete
abbrev Wire (n : Nat) := Fin n
abbrev Density (n : Nat) := Register.Density (Wire n)

/-- A bounded source operation retains the physically important reset basis.
    Erasure to the packed interpreter forgets only that basis. -/
inductive Op (n : Nat) where
  | cx (c t : Wire n) (distinct : c ≠ t)
  | resetZ (q : Wire n)
  | resetX (q : Wire n)
  | mz (q : Wire n) (r : Nat)
  | mx (q : Wire n) (r : Nat)
  | det (d : Nat) (rs : List Nat)
  | obs (o : Nat) (rs : List Nat)
  | noise (loc kind : Nat) (q t : Wire n)
  | tick

def Op.erase {n : Nat} : Op n → Source.Op
  | .cx c t _ => .cx c.val t.val
  | .resetZ q => .resetZ q.val
  | .resetX q => .resetX q.val
  | .mz q r => .mz q.val r
  | .mx q r => .mx q.val r
  | .det d rs => .det d rs
  | .obs o rs => .obs o rs
  | .noise loc kind q t => .noise loc kind q.val t.val
  | .tick => .tick

def Op.frameOp {n : Nat} (op : Op n) : Concrete.Op := op.erase.erase

def bits {n : Nat} (v : Nat) : Register.Bits (Wire n) := fun q => v.testBit q.val

theorem bits_xor {n : Nat} (a b : Nat) :
    bits (n := n) (a ^^^ b) = Register.xorBits (bits a) (bits b) := by
  funext q; exact Nat.testBit_xor _ _ _

@[simp] theorem bits_zero {n : Nat} : bits (n := n) 0 = (fun _ => false) := by
  funext q; simp [bits]

theorem bits_flip {n : Nat} (v : Nat) (q : Wire n) (b : Bool) :
    bits (Concrete.flip v q.val b) = Function.update (bits v) q (Bool.xor (bits v q) b) := by
  funext i
  rw [bits, Linear.flip_bit]
  by_cases h : i = q
  · subst i; simp [bits]
  · have hv : i.val ≠ q.val := fun e => h (Fin.ext e)
    simp [hv, h, bits]

theorem bits_clear {n : Nat} (v : Nat) (q : Wire n) :
    bits (clear v q.val) = Register.clearWire q (bits v) := by
  funext i
  rw [bits, Linear.clear_bit]
  by_cases h : i = q
  · subst i; simp [Register.clearWire]
  · have hv : i.val ≠ q.val := fun e => h (Fin.ext e)
    simp [hv, h, Register.clearWire, bits]

def conjugate {n : Nat} (s : Frame) (ρ : Density n) : Density n :=
  Register.pauli (bits s.x) (bits s.z) ρ

@[simp] theorem conjugate_zero {n : Nat} (ρ : Density n) :
    conjugate Linear.zero ρ = ρ := by
  simp [conjugate, Linear.zero]

theorem conjugate_compose {n : Nat} (a b : Frame) (ρ : Density n) :
    conjugate a (conjugate b ρ) = conjugate (Linear.plus a b) ρ := by
  simp only [conjugate, Linear.plus, bits_xor, Register.pauli_compose]

theorem inject_noop (s : Frame) (q t : Nat) (two : Bool) :
    inject s q t 0 two = s := by
  cases two <;> simp [inject, Concrete.flip]

theorem inject_eq_plus (s : Frame) (q t p : Nat) (two : Bool) :
    inject s q t p two = Linear.plus (inject Linear.zero q t p two) s := by
  have h := Linear.inject_plus Linear.zero s q t p 0 two
  simpa only [Linear.zero_plus, Nat.xor_zero, inject_noop] using h

theorem conjugate_inject {n : Nat} (s : Frame) (q t p : Nat) (two : Bool) (ρ : Density n) :
    conjugate (inject Linear.zero q t p two) (conjugate s ρ) =
      conjugate (inject s q t p two) ρ := by
  rw [conjugate_compose, ← inject_eq_plus]

/-- The classical fields are real measurement outcomes and accumulated
    detector/logical parities, not relative-error placeholders. -/
structure State (n : Nat) where
  density : Density n
  record : Nat := 0
  detectors : Nat := 0
  observables : Nat := 0

def withFrame {n : Nat} (s : Frame) (v : State n) : State n where
  density := conjugate s v.density
  record := v.record ^^^ s.record
  detectors := v.detectors ^^^ s.detectors
  observables := v.observables ^^^ s.observables

@[simp] theorem withFrame_zero {n : Nat} (v : State n) : withFrame Linear.zero v = v := by
  cases v; simp [withFrame, Linear.zero, conjugate, bits_zero]

def overwrite (v r : Nat) (b : Bool) : Nat := Concrete.flip (clear v r) r b

theorem overwrite_xor (a b r : Nat) (x y : Bool) :
    overwrite (a ^^^ b) r (Bool.xor x y) = overwrite a r x ^^^ overwrite b r y := by
  simp only [overwrite, Linear.clear_xor, Linear.flip_xor]

theorem overwrite_coupled (a b r : Nat) (m e : Bool) :
    overwrite (a ^^^ b) r m = overwrite a r (Bool.xor m e) ^^^ overwrite b r e := by
  rw [← overwrite_xor]
  have h : Bool.xor (Bool.xor m e) e = m := by cases m <;> cases e <;> rfl
  rw [h]

/-- One unnormalized physical branch. `m` is the observed outcome at a
    measurement; it is ignored at deterministic/noise operations. -/
def step {n : Nat} (fs : List Fault) (m : Bool) (v : State n) : Op n → State n
  | .cx c t _ => { v with density := Register.cnot c t v.density }
  | .resetZ q => { v with density := Register.resetZ q v.density }
  | .resetX q => { v with density := Register.resetX q v.density }
  | .mz q r => { v with
      density := Register.projectZ q m v.density
      record := overwrite v.record r m }
  | .mx q r => { v with
      density := Register.projectX q m v.density
      record := overwrite v.record r m }
  | .det d rs => { v with detectors := Concrete.flip v.detectors d (parity v.record rs) }
  | .obs o rs => { v with observables := Concrete.flip v.observables o (parity v.record rs) }
  | .noise loc kind q t => { v with
      density := conjugate (inject Linear.zero q.val t.val (choice fs loc) (kind == 3)) v.density }
  | .tick => v

def outcomeFlip {n : Nat} (s : Frame) : Op n → Bool
  | .mz q _ => s.x.testBit q.val
  | .mx q _ => s.z.testBit q.val
  | _ => false

#print axioms bits_flip
#print axioms bits_clear
#print axioms conjugate_inject
#print axioms overwrite_coupled
end
end PauliBridge.Coupling
