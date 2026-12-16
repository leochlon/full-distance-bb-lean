import LeanBB.GrossXCertified
import LeanBB.GrossZCertified

namespace LeanBB.GrossCertified

/-- Exact unit-cost distance for both frozen six-round gross-code detector error models.
    The circuit-to-DEM extraction is performed by Stim, outside this theorem. -/
theorem exact_distance_both :
    ExactDistance grossX.model 12 ∧ ExactDistance grossZ.model 12 :=
  ⟨GrossXCertified.exact_distance, GrossZCertified.exact_distance⟩

#print axioms exact_distance_both
end LeanBB.GrossCertified
