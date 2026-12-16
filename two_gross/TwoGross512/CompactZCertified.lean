import TwoGross512.CompactZReduction
import TwoGross512.DataZCertified

namespace TwoGross512.CompactZCertified
open LeanBB
theorem lower : ∀ s, Valid CompactZ.model.faultCount s →
    Failure CompactZ.model.effects s → 18 ≤ s.card :=
  CompactZ.lower_from_data DataZCertified.lower
#print axioms lower
end TwoGross512.CompactZCertified
