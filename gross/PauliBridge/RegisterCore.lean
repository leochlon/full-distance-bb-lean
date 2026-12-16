import PauliBridge.RegisterLocal

namespace PauliBridge.Register
set_option linter.unusedSectionVars false

/- A finite register is indexed by named wires, not by a privileged adjacent
   tensor factor. Density matrices are arbitrary complex matrices: covariance
   therefore also holds for every entangled, positive, normalized input. -/
abbrev Bits (Q : Type) := Q → Bool
abbrev Density (Q : Type) := Bits Q → Bits Q → ℂ

noncomputable section

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def sign (b : Bool) : ℂ := if b then -1 else 1

def xorBits (a b : Bits Q) : Bits Q := fun q => Bool.xor (a q) (b q)

def phase (z a b : Bits Q) : ℂ := ∏ q, sign (z q && Bool.xor (a q) (b q))

/-- Conjugation by the tensor Pauli X^x Z^z; the unobservable global phase
    cancels between the row and column. -/
def pauli (x z : Bits Q) (ρ : Density Q) : Density Q := fun a b =>
  phase z a b * ρ (xorBits a x) (xorBits b x)

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

@[simp] theorem xorBits_zero (a : Bits Q) : xorBits a (fun _ => false) = a := by
  funext q; simp [xorBits]

@[simp] theorem xorBits_self (a : Bits Q) : xorBits a a = (fun _ => false) := by
  funext q; simp [xorBits]

theorem xorBits_assoc (a b c : Bits Q) :
    xorBits (xorBits a b) c = xorBits a (xorBits b c) := by
  funext q; exact Bool.xor_assoc _ _ _

theorem xorBits_comm (a b : Bits Q) : xorBits a b = xorBits b a := by
  funext q; exact Bool.xor_comm _ _

@[simp] theorem phase_diag (z a : Bits Q) : phase z a a = 1 := by
  simp [phase, sign]

@[simp] theorem phase_zero (a b : Bits Q) : phase (fun _ => false) a b = 1 := by
  simp [phase, sign]

theorem phase_shift (z a b x : Bits Q) :
    phase z (xorBits a x) (xorBits b x) = phase z a b := by
  apply Finset.prod_congr rfl
  intro q hq
  change sign (z q && Bool.xor (Bool.xor (a q) (x q)) (Bool.xor (b q) (x q))) = _
  cases a q <;> cases b q <;> cases x q <;> rfl

theorem phase_xor (z w a b : Bits Q) :
    phase (xorBits z w) a b = phase z a b * phase w a b := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  change sign (Bool.xor (z q) (w q) && Bool.xor (a q) (b q)) = _
  cases z q <;> cases w q <;> cases a q <;> cases b q <;> simp [sign]

@[simp] theorem pauli_zero (ρ : Density Q) :
    pauli (fun _ => false) (fun _ => false) ρ = ρ := by
  funext a b; simp [pauli]

theorem pauli_compose (x z u v : Bits Q) (ρ : Density Q) :
    pauli x z (pauli u v ρ) = pauli (xorBits x u) (xorBits z v) ρ := by
  funext a b
  simp only [pauli, phase_shift, phase_xor, xorBits_assoc]
  ring

/-- Complex trace of an unnormalized branch, the algebraic Born weight. -/
def trace (ρ : Density Q) : ℂ := ∑ a, ρ a a

def xorEquiv (x : Bits Q) : Bits Q ≃ Bits Q where
  toFun a := xorBits a x
  invFun a := xorBits a x
  left_inv a := by simp [xorBits_assoc]
  right_inv a := by simp [xorBits_assoc]

/-- Relative Pauli conjugation preserves every branch weight. No assumption
    about the input matrix, positivity, or ideal outcomes is used. -/
theorem trace_pauli (x z : Bits Q) (ρ : Density Q) :
    trace (pauli x z ρ) = trace ρ := by
  simp only [trace, pauli, phase_diag, one_mul]
  exact (xorEquiv x).sum_comp (fun a => ρ a a)

abbrev Rest (q : Q) := { r : Q // r ≠ q }

def rest (q : Q) (a : Bits Q) : Bits (Rest q) := fun r => a r.1

def join (q : Q) (a : Bool × Bits (Rest q)) : Bits Q := fun r =>
  if h : r = q then a.1 else a.2 ⟨r, h⟩

@[simp] theorem join_at (q : Q) (a : Bool × Bits (Rest q)) : join q a q = a.1 := by
  simp [join]

@[simp] theorem join_rest (q : Q) (a : Bool × Bits (Rest q)) : rest q (join q a) = a.2 := by
  funext r; simp [rest, join, r.property]

@[simp] theorem join_split (q : Q) (a : Bits Q) : join q (a q, rest q a) = a := by
  funext r; by_cases h : r = q <;> simp [join, rest, h]

def splitEquiv (q : Q) : Bits Q ≃ Bool × Bits (Rest q) where
  toFun a := (a q, rest q a)
  invFun := join q
  left_inv := join_split q
  right_inv a := by simp

def focus (q : Q) (ρ : Density Q) : Quantum.Density (Bits (Rest q)) :=
  fun a b => ρ (join q a) (join q b)

def unfocus (q : Q) (ρ : Quantum.Density (Bits (Rest q))) : Density Q :=
  fun a b => ρ (a q, rest q a) (b q, rest q b)

@[simp] theorem unfocus_focus (q : Q) (ρ : Density Q) : unfocus q (focus q ρ) = ρ := by
  funext a b; simp [unfocus, focus]

@[simp] theorem focus_unfocus (q : Q) (ρ : Quantum.Density (Bits (Rest q))) :
    focus q (unfocus q ρ) = ρ := by
  funext a b; simp [unfocus, focus]

theorem focus_injective (q : Q) : Function.Injective (focus (Q := Q) q) := by
  intro ρ σ h
  have := congrArg (unfocus q) h
  simpa using this

theorem phase_split (q : Q) (z : Bits Q) (a b : Bool × Bits (Rest q)) :
    phase z (join q a) (join q b) =
      sign (z q && Bool.xor a.1 b.1) * phase (rest q z) a.2 b.2 := by
  unfold phase
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ q]
  simp only [join_at]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  simp [rest, join, r.property]

theorem xorBits_join (q : Q) (a : Bool × Bits (Rest q)) (x : Bits Q) :
    xorBits (join q a) x = join q (Bool.xor a.1 (x q), xorBits a.2 (rest q x)) := by
  funext r
  by_cases h : r = q <;> simp [xorBits, join, rest, h]

/-- The Pauli action on every spectator wire, leaving the focused wire alone. -/
def onRest (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) : Quantum.Density (Bits Q) :=
  fun a b => phase z a.2 b.2 * ρ (a.1, xorBits a.2 x) (b.1, xorBits b.2 x)

theorem pauliDensity_eq {E : Type} (x z : Bool) (ρ : Quantum.Density E)
    (a b : Bool × E) :
    Quantum.pauliDensity x z ρ a b =
      sign (z && Bool.xor a.1 b.1) * ρ (Bool.xor a.1 x, a.2) (Bool.xor b.1 x, b.2) := by
  rcases a with ⟨a,e⟩; rcases b with ⟨b,f⟩
  cases x <;> cases z <;> cases a <;> cases b <;> simp [Quantum.pauliDensity, sign]

/-- Arbitrary wire embedding factors the full tensor Pauli into its active
    factor and all spectator factors, even for entangled states. -/
theorem focus_pauli (q : Q) (x z : Bits Q) (ρ : Density Q) :
    focus q (pauli x z ρ) =
      Quantum.pauliDensity (x q) (z q) (onRest (rest q x) (rest q z) (focus q ρ)) := by
  funext a b
  rw [pauliDensity_eq]
  change phase z (join q a) (join q b) *
    ρ (xorBits (join q a) x) (xorBits (join q b) x) = _
  rw [phase_split, xorBits_join, xorBits_join]
  simp only [onRest, focus]
  ring

#print axioms pauli_compose
#print axioms trace_pauli
#print axioms focus_pauli

end
end PauliBridge.Register
