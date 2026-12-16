import LeanBB.GrossZEnumeration
import LeanBB.GrossZAllLifts
import LeanBB.GrossZFullProjection
import LeanBB.Refinement
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace LeanBB.GrossZCertified

theorem sector_lower : DistanceAtLeast GrossZSector.model 12 :=
  refinement_lower_bound GrossZSector.model GrossZFast.model.n GrossZFast.model.effects
    GrossZLift.projection GrossZLift.cls GrossZLift.choices
    (by
      intro i hi c hc
      change GrossZLift.image i = some c at hc
      simp [GrossZLift.cls,hc])
    (fun i hi c hc => GrossZLift.choice_of_some i c hi hc)
    GrossZPatterns.patterns GrossZPatterns.count GrossZEnumeration.lower GrossZEnumeration.recognized_small
    GrossZAllLifts.all_no_lift

theorem lower : DistanceAtLeast grossZ.model 12 :=
  transfer_model_lower_bound grossZ.model GrossZSector.model 12 GrossZFullProjection.projection sector_lower

theorem exact_distance : ExactDistance grossZ.model 12 := ⟨lower,grossZ.distance_upper⟩

#print axioms sector_lower
#print axioms lower
#print axioms exact_distance
end LeanBB.GrossZCertified
