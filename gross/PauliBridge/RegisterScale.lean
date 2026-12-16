import PauliBridge.RegisterLeft
namespace PauliBridge.Register
noncomputable section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem projectZ_scale (q : Q) (m : Bool) (c : ℂ) (ρ : Density Q) :
    projectZ q m (scale c ρ) = scale c (projectZ q m ρ) := by
  apply focus_injective q
  simp only [projectZ, focus_unfocus, focus_scale]
  funext a b
  by_cases h : a.1 = m ∧ b.1 = m <;> simp [Quantum.projectZ, scale, h]

theorem projectX_scale (q : Q) (m : Bool) (c : ℂ) (ρ : Density Q) :
    projectX q m (scale c ρ) = scale c (projectX q m ρ) := by
  apply focus_injective q
  simp only [projectX, focus_unfocus, focus_scale]
  funext a b
  simp only [Quantum.projectX, scale]
  ring

theorem resetZ_scale (q : Q) (c : ℂ) (ρ : Density Q) :
    resetZ q (scale c ρ) = scale c (resetZ q ρ) := by
  apply focus_injective q
  simp only [resetZ, focus_unfocus, focus_scale]
  funext a b
  by_cases h : a.1 = false ∧ b.1 = false <;> simp [Quantum.resetZ, scale, h, mul_add]

theorem resetX_scale (q : Q) (c : ℂ) (ρ : Density Q) :
    resetX q (scale c ρ) = scale c (resetX q ρ) := by
  apply focus_injective q
  simp only [resetX, focus_unfocus, focus_scale]
  funext a b
  simp only [Quantum.resetX, scale]
  ring

theorem cnot_scale (q t : Q) (c : ℂ) (ρ : Density Q) :
    cnot q t (scale c ρ) = scale c (cnot q t ρ) := rfl

#print axioms projectX_scale
#print axioms resetX_scale
end
end PauliBridge.Register
