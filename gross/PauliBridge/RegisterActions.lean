import PauliBridge.RegisterCore

namespace PauliBridge.Register
set_option linter.unusedSectionVars false
noncomputable section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem projectZ_onRest (m : Bool) (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.projectZ m (onRest x z ρ) = onRest x z (Quantum.projectZ m ρ) := by
  funext a b
  by_cases h : a.1 = m ∧ b.1 = m <;> simp [Quantum.projectZ, onRest, h]

theorem projectX_onRest (m : Bool) (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.projectX m (onRest x z ρ) = onRest x z (Quantum.projectX m ρ) := by
  funext a b
  simp only [Quantum.projectX, onRest]
  ring

theorem resetZ_onRest (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.resetZ (onRest x z ρ) = onRest x z (Quantum.resetZ ρ) := by
  funext a b
  by_cases h : a.1 = false ∧ b.1 = false
  · simp [Quantum.resetZ, onRest, h, mul_add]
  · simp [Quantum.resetZ, onRest, h]

theorem resetX_onRest (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.resetX (onRest x z ρ) = onRest x z (Quantum.resetX ρ) := by
  funext a b
  simp only [Quantum.resetX, onRest]
  ring

/-- Actual unnormalized projective instrument at any named register wire. -/
def projectZ (q : Q) (m : Bool) (ρ : Density Q) : Density Q :=
  unfocus q (Quantum.projectZ m (focus q ρ))

def projectX (q : Q) (m : Bool) (ρ : Density Q) : Density Q :=
  unfocus q (Quantum.projectX m (focus q ρ))

/-- Trace-and-prepare channels; the Z and X reset bases remain distinct. -/
def resetZ (q : Q) (ρ : Density Q) : Density Q :=
  unfocus q (Quantum.resetZ (focus q ρ))

def resetX (q : Q) (ρ : Density Q) : Density Q :=
  unfocus q (Quantum.resetX (focus q ρ))

def clearWire (q : Q) (x : Bits Q) : Bits Q := Function.update x q false

@[simp] theorem clearWire_at (q : Q) (x : Bits Q) : clearWire q x q = false := by
  simp [clearWire]

@[simp] theorem clearWire_rest (q : Q) (x : Bits Q) : rest q (clearWire q x) = rest q x := by
  funext r; simp [clearWire, rest, r.property]

/-- Register-wide Z-measurement coupling, including all spectator errors. -/
theorem projectZ_pauli (q : Q) (m : Bool) (x z : Bits Q) (ρ : Density Q) :
    projectZ q m (pauli x z ρ) = pauli x z (projectZ q (Bool.xor m (x q)) ρ) := by
  apply focus_injective q
  simp only [projectZ, focus_unfocus, focus_pauli]
  rw [Quantum.projectZ_pauli, projectZ_onRest]

/-- Register-wide X-measurement coupling, including all spectator errors. -/
theorem projectX_pauli (q : Q) (m : Bool) (x z : Bits Q) (ρ : Density Q) :
    projectX q m (pauli x z ρ) = pauli x z (projectX q (Bool.xor m (z q)) ρ) := by
  apply focus_injective q
  simp only [projectX, focus_unfocus, focus_pauli]
  rw [Quantum.projectX_pauli, projectX_onRest]

theorem resetZ_pauli (q : Q) (x z : Bits Q) (ρ : Density Q) :
    resetZ q (pauli x z ρ) =
      pauli (clearWire q x) (clearWire q z) (resetZ q ρ) := by
  apply focus_injective q
  simp only [resetZ, focus_unfocus, focus_pauli, clearWire_at, clearWire_rest]
  rw [Quantum.resetZ_pauli, resetZ_onRest]
  funext a b; simp [Quantum.pauliDensity]

theorem resetX_pauli (q : Q) (x z : Bits Q) (ρ : Density Q) :
    resetX q (pauli x z ρ) =
      pauli (clearWire q x) (clearWire q z) (resetX q ρ) := by
  apply focus_injective q
  simp only [resetX, focus_unfocus, focus_pauli, clearWire_at, clearWire_rest]
  rw [Quantum.resetX_pauli, resetX_onRest]
  rfl

/-- Outcome relabeling preserves the exact algebraic Born weight. This is
    stronger than a conditional statement about nonzero branches. -/
theorem bornZ_coupling (q : Q) (m : Bool) (x z : Bits Q) (ρ : Density Q) :
    trace (projectZ q m (pauli x z ρ)) = trace (projectZ q (Bool.xor m (x q)) ρ) := by
  rw [projectZ_pauli, trace_pauli]

theorem bornX_coupling (q : Q) (m : Bool) (x z : Bits Q) (ρ : Density Q) :
    trace (projectX q m (pauli x z ρ)) = trace (projectX q (Bool.xor m (z q)) ρ) := by
  rw [projectX_pauli, trace_pauli]

#print axioms projectZ_pauli
#print axioms projectX_pauli
#print axioms resetZ_pauli
#print axioms resetX_pauli
#print axioms bornZ_coupling
#print axioms bornX_coupling
end
end PauliBridge.Register
