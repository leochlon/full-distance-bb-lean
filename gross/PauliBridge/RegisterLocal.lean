import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PauliBridge.Quantum

/- Layer Q, limited but not a rule-table tautology. These operators act on
   complex amplitudes/density entries. X^x Z^z represents Y up to global phase.
   No normalized-state or general probabilistic circuit theorem is claimed. -/
abbrev Ket2 := (Bool × Bool) → ℂ

def pauli2 (xc zc xt zt : Bool) (ψ : Ket2) : Ket2 := fun b =>
  let a := (Bool.xor b.1 xc, Bool.xor b.2 xt)
  if Bool.xor (zc && a.1) (zt && a.2) then -ψ a else ψ a

def cnot (ψ : Ket2) : Ket2 := fun b => ψ (b.1, Bool.xor b.2 b.1)

theorem cnot_pauli (xc zc xt zt : Bool) (ψ : Ket2) :
    cnot (pauli2 xc zc xt zt ψ) =
      pauli2 xc (Bool.xor zc zt) (Bool.xor xt xc) zt (cnot ψ) := by
  funext b
  rcases b with ⟨a,b⟩
  cases xc <;> cases zc <;> cases xt <;> cases zt <;>
    cases a <;> cases b <;> rfl

/- The arbitrary spectator type E allows entanglement with the rest of a
   register: these are identities on every pair of spectator matrix indices. -/
abbrev Density (E : Type) := (Bool × E) → (Bool × E) → ℂ

def pauliDensity {E : Type} (x z : Bool) (ρ : Density E) : Density E := fun a b =>
  let u := (Bool.xor a.1 x, a.2)
  let v := (Bool.xor b.1 x, b.2)
  if Bool.xor (z && u.1) (z && v.1) then -ρ u v else ρ u v

/- Unnormalized projective instrument branch P_m ρ P_m. -/
def projectZ {E : Type} (m : Bool) (ρ : Density E) : Density E := fun a b =>
  if a.1 = m ∧ b.1 = m then ρ a b else 0

theorem projectZ_pauli {E : Type} (x z m : Bool) (ρ : Density E) :
    projectZ m (pauliDensity x z ρ) =
      pauliDensity x z (projectZ (Bool.xor m x) ρ) := by
  funext a b
  rcases a with ⟨a,e⟩
  rcases b with ⟨b,f⟩
  cases x <;> cases z <;> cases m <;> cases a <;> cases b <;>
    simp [projectZ, pauliDensity]

/- Reset is |0><0| tensor partial trace over the reset qubit. -/
def resetZ {E : Type} (ρ : Density E) : Density E := fun a b =>
  if a.1 = false ∧ b.1 = false then
    ρ (false, a.2) (false, b.2) + ρ (true, a.2) (true, b.2)
  else 0

theorem resetZ_pauli {E : Type} (x z : Bool) (ρ : Density E) :
    resetZ (pauliDensity x z ρ) = resetZ ρ := by
  funext a b
  rcases a with ⟨a,e⟩
  rcases b with ⟨b,f⟩
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [resetZ, pauliDensity, add_comm]

#print axioms cnot_pauli
#print axioms projectZ_pauli
#print axioms resetZ_pauli
end PauliBridge.Quantum


namespace PauliBridge.Quantum

def signX (m a : Bool) : ℂ := if m && a then -1 else 1

/- Explicit matrix entries of P_m ρ P_m for X-basis projectors
   P_m = |+_m><+_m|. The /4 is from the two factors of 1/2. -/
noncomputable def projectX {E : Type} (m : Bool) (ρ : Density E) : Density E := fun a b =>
  (ρ (false,a.2) (false,b.2) + signX m true * ρ (false,a.2) (true,b.2) +
    signX m true * ρ (true,a.2) (false,b.2) + ρ (true,a.2) (true,b.2)) *
    signX m a.1 * signX m b.1 / 4

theorem projectX_pauli {E : Type} (x z m : Bool) (ρ : Density E) :
    projectX m (pauliDensity x z ρ) =
      pauliDensity x z (projectX (Bool.xor m z) ρ) := by
  funext a b
  rcases a with ⟨a,e⟩
  rcases b with ⟨b,f⟩
  cases x <;> cases z <;> cases m <;> cases a <;> cases b <;>
    simp [projectX, pauliDensity, signX] <;> ring

/- |+><+| tensor the partial trace. -/
noncomputable def resetX {E : Type} (ρ : Density E) : Density E := fun a b =>
  (ρ (false,a.2) (false,b.2) + ρ (true,a.2) (true,b.2)) / 2

theorem resetX_pauli {E : Type} (x z : Bool) (ρ : Density E) :
    resetX (pauliDensity x z ρ) = resetX ρ := by
  funext a b
  cases x <;> cases z <;> simp [resetX, pauliDensity, add_comm]

#print axioms projectX_pauli
#print axioms resetX_pauli
end PauliBridge.Quantum


namespace PauliBridge.QuantumPair
/- Density-level CNOT covariance for two active wires and arbitrary spectator.
   This is an operator-entry identity, not a complete circuit theorem. -/
abbrev Density (E : Type) := (Bool × Bool × E) → (Bool × Bool × E) → ℂ

def pauli {E : Type} (xc zc xt zt : Bool) (ρ : Density E) : Density E := fun a b =>
  let u := (Bool.xor a.1 xc, Bool.xor a.2.1 xt, a.2.2)
  let v := (Bool.xor b.1 xc, Bool.xor b.2.1 xt, b.2.2)
  if Bool.xor (Bool.xor (zc && u.1) (zt && u.2.1))
      (Bool.xor (zc && v.1) (zt && v.2.1)) then -ρ u v else ρ u v

def cnot {E : Type} (ρ : Density E) : Density E := fun a b =>
  ρ (a.1, Bool.xor a.2.1 a.1, a.2.2) (b.1, Bool.xor b.2.1 b.1, b.2.2)

theorem cnot_density_covariance {E : Type} (xc zc xt zt : Bool) (ρ : Density E) :
    cnot (pauli xc zc xt zt ρ) =
      pauli xc (Bool.xor zc zt) (Bool.xor xt xc) zt (cnot ρ) := by
  funext a b
  rcases a with ⟨a,c,e⟩
  rcases b with ⟨b,d,f⟩
  cases xc <;> cases zc <;> cases xt <;> cases zt <;>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

#print axioms cnot_density_covariance
end PauliBridge.QuantumPair
