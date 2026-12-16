import PauliBridge.ReducedModels
import LeanBB.GrossXCertified
import LeanBB.GrossZCertified

namespace PauliBridge.ReducedTargets
open LeanBB Concrete.Linear

theorem x_lower : DistanceAtLeast xTarget 12 := by
  intro fs hf
  have hv : Valid GrossXFast.model.n (fs : Multiset Nat) := by
    intro i hi
    exact hf.1 i (by simpa using hi)
  have he : totalEffect xTarget fs =
      effect GrossXFast.model.effects (fs : Multiset Nat) :=
    totalEffect_eq_effect xTarget fs
  have hfail : Failure GrossXFast.model.effects (fs : Multiset Nat) := by
    constructor
    · rw [← he]
      exact hf.2.1
    · rw [← he]
      exact hf.2.2
  simpa only [Multiset.coe_card] using GrossXCertified.collapsed_lower _ hv hfail

theorem z_lower : DistanceAtLeast zTarget 12 := GrossZCertified.sector_lower

#print axioms x_lower
#print axioms z_lower
end PauliBridge.ReducedTargets
