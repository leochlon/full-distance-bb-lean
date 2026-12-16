import PauliBridge.RegisterActions
import PauliBridge.RegisterCNOT

namespace PauliBridge.Register
set_option linter.unusedSectionVars false
noncomputable section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def scale {A : Type} (c : ℂ) (ρ : A → A → ℂ) := fun a b => c * ρ a b

def character (z a : Bits Q) : ℂ := phase z a (fun _ => false)

/-- Left multiplication by X^x Z^z, needed for branch stabilizer statements.
    Unlike conjugation this retains the physically relevant eigenvalue sign. -/
def leftPauli (x z : Bits Q) (ρ : Density Q) : Density Q := fun a b =>
  character z (xorBits a x) * ρ (xorBits a x) b

def localLeft {E : Type} (x z : Bool) (ρ : Quantum.Density E) : Quantum.Density E := fun a b =>
  sign (z && Bool.xor a.1 x) * ρ (Bool.xor a.1 x, a.2) b

def restLeft (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) : Quantum.Density (Bits Q) := fun a b =>
  character z (xorBits a.2 x) * ρ (a.1, xorBits a.2 x) b

@[simp] theorem leftPauli_zero (ρ : Density Q) :
    leftPauli (fun _ => false) (fun _ => false) ρ = ρ := by
  funext a b; simp [leftPauli, character]

@[simp] theorem localLeft_zero {E : Type} (ρ : Quantum.Density E) :
    localLeft false false ρ = ρ := by
  funext a b; simp [localLeft]

@[simp] theorem scale_one {A : Type} (ρ : A → A → ℂ) : scale 1 ρ = ρ := by
  funext a b; simp [scale]

theorem scale_scale {A : Type} (c d : ℂ) (ρ : A → A → ℂ) :
    scale c (scale d ρ) = scale (c*d) ρ := by
  funext a b; simp [scale, mul_assoc]

theorem focus_scale (q : Q) (c : ℂ) (ρ : Density Q) :
    focus q (scale c ρ) = scale c (focus q ρ) := rfl

theorem character_at_wire (q : Q) (z a : Bits Q) :
    character z a = sign (z q && a q) * character (rest q z) (rest q a) := by
  rw [character, phase_at_wire q]
  simp only [Bool.xor_false]
  rfl

theorem focus_leftPauli (q : Q) (x z : Bits Q) (ρ : Density Q) :
    focus q (leftPauli x z ρ) =
      localLeft (x q) (z q) (restLeft (rest q x) (rest q z) (focus q ρ)) := by
  funext a b
  change character z (xorBits (join q a) x) * ρ (xorBits (join q a) x) (join q b) = _
  rw [xorBits_join, character_at_wire q]
  simp only [join_at, join_rest, localLeft, restLeft, focus]
  ring

theorem projectZ_restLeft (m : Bool) (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.projectZ m (restLeft x z ρ) = restLeft x z (Quantum.projectZ m ρ) := by
  funext a b
  by_cases h : a.1 = m ∧ b.1 = m <;> simp [Quantum.projectZ, restLeft, h]

theorem projectX_restLeft (m : Bool) (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.projectX m (restLeft x z ρ) = restLeft x z (Quantum.projectX m ρ) := by
  funext a b
  simp only [Quantum.projectX, restLeft]
  ring

theorem resetZ_restLeft (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.resetZ (restLeft x z ρ) = restLeft x z (Quantum.resetZ ρ) := by
  funext a b
  by_cases h : a.1 = false ∧ b.1 = false <;> simp [Quantum.resetZ, restLeft, h, mul_add]

theorem resetX_restLeft (x z : Bits Q) (ρ : Quantum.Density (Bits Q)) :
    Quantum.resetX (restLeft x z ρ) = restLeft x z (Quantum.resetX ρ) := by
  funext a b
  simp only [Quantum.resetX, restLeft]
  ring

theorem localLeft_projectZ {E : Type} (z k m : Bool) (ρ : Quantum.Density E) :
    localLeft false z (Quantum.projectZ m ρ) =
      scale (sign (k && m)) (Quantum.projectZ m (localLeft false (Bool.xor z k) ρ)) := by
  funext a b
  rcases a with ⟨a,e⟩; rcases b with ⟨b,f⟩
  cases z <;> cases k <;> cases m <;> cases a <;> cases b <;>
    simp [localLeft, Quantum.projectZ, scale, sign]

theorem localLeft_projectX {E : Type} (x k m : Bool) (ρ : Quantum.Density E) :
    localLeft x false (Quantum.projectX m ρ) =
      scale (sign (k && m)) (Quantum.projectX m (localLeft (Bool.xor x k) false ρ)) := by
  funext a b
  rcases a with ⟨a,e⟩; rcases b with ⟨b,f⟩
  cases x <;> cases k <;> cases m <;> cases a <;> cases b <;>
    simp [localLeft, Quantum.projectX, Quantum.signX, scale, sign] <;> ring

theorem localLeft_resetZ {E : Type} (z : Bool) (ρ : Quantum.Density E) :
    localLeft false z (Quantum.resetZ ρ) = Quantum.resetZ ρ := by
  funext a b
  rcases a with ⟨a,e⟩; rcases b with ⟨b,f⟩
  cases z <;> cases a <;> cases b <;> simp [localLeft, Quantum.resetZ, sign]

theorem localLeft_resetX {E : Type} (x : Bool) (ρ : Quantum.Density E) :
    localLeft x false (Quantum.resetX ρ) = Quantum.resetX ρ := by
  funext a b; simp [localLeft, Quantum.resetX]

def flipWire (q : Q) (z : Bits Q) (k : Bool) : Bits Q :=
  Function.update z q (Bool.xor (z q) k)

@[simp] theorem flipWire_at (q : Q) (z : Bits Q) (k : Bool) :
    flipWire q z k q = Bool.xor (z q) k := by simp [flipWire]

@[simp] theorem flipWire_rest (q : Q) (z : Bits Q) (k : Bool) :
    rest q (flipWire q z k) = rest q z := by
  funext r; simp [rest, flipWire, r.property]

/-- Backwards branch-stabilizer rule for a Z measurement. The side condition
    excludes an anticommuting X component on the measured wire. -/
theorem leftPauli_projectZ (q : Q) (x z : Bits Q) (hx : x q = false)
    (k m : Bool) (ρ : Density Q) :
    leftPauli x z (projectZ q m ρ) =
      scale (sign (k && m)) (projectZ q m (leftPauli x (flipWire q z k) ρ)) := by
  apply focus_injective q
  simp only [focus_leftPauli, focus_scale, projectZ, focus_unfocus,
    flipWire_at, flipWire_rest, hx]
  rw [← projectZ_restLeft, localLeft_projectZ]

theorem leftPauli_projectX (q : Q) (x z : Bits Q) (hz : z q = false)
    (k m : Bool) (ρ : Density Q) :
    leftPauli x z (projectX q m ρ) =
      scale (sign (k && m)) (projectX q m (leftPauli (flipWire q x k) z ρ)) := by
  apply focus_injective q
  simp only [focus_leftPauli, focus_scale, projectX, focus_unfocus,
    flipWire_at, flipWire_rest, hz]
  rw [← projectX_restLeft, localLeft_projectX]

theorem leftPauli_resetZ (q : Q) (x z : Bits Q) (hx : x q = false) (ρ : Density Q) :
    leftPauli x z (resetZ q ρ) =
      resetZ q (leftPauli (clearWire q x) (clearWire q z) ρ) := by
  apply focus_injective q
  simp only [focus_leftPauli, resetZ, focus_unfocus, clearWire_at, clearWire_rest, hx, localLeft_zero]
  rw [← resetZ_restLeft, localLeft_resetZ]

theorem leftPauli_resetX (q : Q) (x z : Bits Q) (hz : z q = false) (ρ : Density Q) :
    leftPauli x z (resetX q ρ) =
      resetX q (leftPauli (clearWire q x) (clearWire q z) ρ) := by
  apply focus_injective q
  simp only [focus_leftPauli, resetX, focus_unfocus, clearWire_at, clearWire_rest, hz, localLeft_zero]
  rw [← resetX_restLeft, localLeft_resetX]

theorem character_cnot (c t : Q) (h : c ≠ t) (z a : Bits Q) :
    character z (cnotBits c t a) = character (cnotBits t c z) a := by
  have hz : cnotBits c t (fun _ => false) = (fun _ => false) := by
    funext i; by_cases hi : i = t <;> simp [cnotBits, hi]
  simpa only [hz] using phase_cnot c t h z a (fun _ => false)

theorem leftPauli_cnot (c t : Q) (h : c ≠ t) (x z : Bits Q) (ρ : Density Q) :
    leftPauli x z (cnot c t ρ) =
      cnot c t (leftPauli (cnotBits c t x) (cnotBits t c z) ρ) := by
  funext a b
  simp only [leftPauli, cnot]
  rw [← cnotBits_xor, character_cnot c t h, cnotBits_involutive t c (Ne.symm h) z]

#print axioms focus_leftPauli
#print axioms leftPauli_projectZ
#print axioms leftPauli_projectX
#print axioms leftPauli_resetZ
#print axioms leftPauli_resetX
#print axioms leftPauli_cnot
end
end PauliBridge.Register
