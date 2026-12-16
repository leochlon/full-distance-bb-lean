import PauliBridge.RegisterCore

namespace PauliBridge.Register
set_option linter.unusedSectionVars false
noncomputable section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The computational-basis permutation for CNOT on any two named wires. -/
def cnotBits (c t : Q) (a : Bits Q) : Bits Q :=
  Function.update a t (Bool.xor (a t) (a c))

@[simp] theorem cnotBits_at (c t : Q) (a : Bits Q) :
    cnotBits c t a t = Bool.xor (a t) (a c) := by
  simp [cnotBits]

theorem cnotBits_ne (c t i : Q) (h : i ≠ t) (a : Bits Q) :
    cnotBits c t a i = a i := by
  simp [cnotBits, h]

theorem cnotBits_xor (c t : Q) (a x : Bits Q) :
    cnotBits c t (xorBits a x) = xorBits (cnotBits c t a) (cnotBits c t x) := by
  funext i
  by_cases h : i = t
  · subst i
    simp only [cnotBits_at, xorBits]
    cases a t <;> cases x t <;> cases a c <;> cases x c <;> rfl
  · simp [cnotBits, xorBits, h]

theorem cnotBits_involutive (c t : Q) (h : c ≠ t) :
    Function.Involutive (cnotBits c t) := by
  intro a; funext i
  by_cases hi : i = t
  · subst i
    simp only [cnotBits_at, cnotBits_ne c t c h]
    cases a t <;> cases a c <;> rfl
  · simp [cnotBits, hi]

/-- Conjugation by the actual CNOT permutation matrix. -/
def cnot (c t : Q) (ρ : Density Q) : Density Q := fun a b =>
  ρ (cnotBits c t a) (cnotBits c t b)

theorem phase_at_wire (q : Q) (z a b : Bits Q) :
    phase z a b = sign (z q && Bool.xor (a q) (b q)) *
      phase (rest q z) (rest q a) (rest q b) := by
  unfold phase
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ q]
  rfl

theorem phase_at_two (c t : Q) (h : t ≠ c) (z a b : Bits Q) :
    phase z a b = sign (z c && Bool.xor (a c) (b c)) *
      (sign (z t && Bool.xor (a t) (b t)) *
        phase (rest (⟨t,h⟩ : Rest c) (rest c z))
          (rest (⟨t,h⟩ : Rest c) (rest c a))
          (rest (⟨t,h⟩ : Rest c) (rest c b))) := by
  rw [phase_at_wire c, phase_at_wire (⟨t,h⟩ : Rest c)]
  rfl

theorem cnotBits_rest_rest (c t : Q) (h : t ≠ c) (a : Bits Q) :
    rest (⟨t,h⟩ : Rest c) (rest c (cnotBits c t a)) =
      rest (⟨t,h⟩ : Rest c) (rest c a) := by
  funext i
  have hi : i.1.1 ≠ t := fun e => i.property (Subtype.ext e)
  simp [rest, cnotBits, hi]

theorem reverse_cnotBits_rest_rest (c t : Q) (h : t ≠ c) (a : Bits Q) :
    rest (⟨t,h⟩ : Rest c) (rest c (cnotBits t c a)) =
      rest (⟨t,h⟩ : Rest c) (rest c a) := by
  funext i
  simp [rest, cnotBits, i.1.property]

theorem phase_cnot (c t : Q) (h : c ≠ t) (z a b : Bits Q) :
    phase z (cnotBits c t a) (cnotBits c t b) =
      phase (cnotBits t c z) a b := by
  rw [phase_at_two c t (Ne.symm h) z (cnotBits c t a) (cnotBits c t b)]
  rw [phase_at_two c t (Ne.symm h) (cnotBits t c z) a b]
  rw [cnotBits_rest_rest, cnotBits_rest_rest, reverse_cnotBits_rest_rest]
  simp only [cnotBits_at, cnotBits_ne c t c h, cnotBits_ne t c t (Ne.symm h)]
  cases z c <;> cases z t <;> cases a c <;> cases a t <;>
    cases b c <;> cases b t <;> simp [sign]

/-- Full-register CNOT covariance with the exact symplectic frame update.
    Control and target can be arbitrary distinct wires; all spectator Pauli
    factors and every entangled matrix entry are included. -/
theorem cnot_pauli (c t : Q) (h : c ≠ t) (x z : Bits Q) (ρ : Density Q) :
    cnot c t (pauli x z ρ) =
      pauli (cnotBits c t x) (cnotBits t c z) (cnot c t ρ) := by
  funext a b
  simp only [cnot, pauli, phase_cnot c t h, cnotBits_xor]
  rw [cnotBits_involutive c t h x]

#print axioms cnotBits_involutive
#print axioms cnot_pauli
end
end PauliBridge.Register
