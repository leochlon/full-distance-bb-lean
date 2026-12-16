import TwoGross512.RawXModel
import TwoGross512.RawZModel
import TwoGross512.CompactXCertified
import TwoGross512.CompactZCertified

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace TwoGross512.Certified
open LeanBB

theorem lower_X : DistanceAtLeast RawX.model 18 :=
  transfer_lower_bound RawX.model CompactX.model.effects CompactX.model.faultCount 18
    RawX.projection CompactXCertified.lower

theorem lower_Z : DistanceAtLeast RawZ.model 18 :=
  transfer_lower_bound RawZ.model CompactZ.model.effects CompactZ.model.faultCount 18
    RawZ.projection CompactZCertified.lower

theorem exact_distance_X : ExactDistance RawX.model 18 := ⟨lower_X, RawX.distance_upper⟩
theorem exact_distance_Z : ExactDistance RawZ.model 18 := ⟨lower_Z, RawZ.distance_upper⟩

theorem exact_distance_both : ExactDistance RawX.model 18 ∧ ExactDistance RawZ.model 18 :=
  ⟨exact_distance_X, exact_distance_Z⟩

#print axioms lower_X
#print axioms lower_Z
#print axioms exact_distance_X
#print axioms exact_distance_Z
#print axioms exact_distance_both
end TwoGross512.Certified
