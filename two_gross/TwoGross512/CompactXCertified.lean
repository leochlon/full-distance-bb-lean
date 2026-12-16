import TwoGross512.CompactXReduction
import TwoGross512.DataXCertified

namespace TwoGross512.CompactXCertified
open LeanBB
theorem lower : ∀ s, Valid CompactX.model.faultCount s →
    Failure CompactX.model.effects s → 18 ≤ s.card :=
  CompactX.lower_from_data DataXCertified.lower
#print axioms lower
end TwoGross512.CompactXCertified
