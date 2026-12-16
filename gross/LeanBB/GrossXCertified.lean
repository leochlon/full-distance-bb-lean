import LeanBB.GrossXAssembly.A000Root
import LeanBB.GrossXAssembly.A002Root
import LeanBB.GrossXRankChunks.A003Join
import LeanBB.GrossXRankChunks.A005Join
import LeanBB.GrossXRankChunks.A006Join
import LeanBB.GrossXRankChunks.A015Join
import LeanBB.GrossXRankChunks.A432Join
import LeanBB.GrossXRankChunks.A433Join
import LeanBB.GrossXReduction
import LeanBB.GrossXProjection
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 2000
namespace LeanBB.GrossXCertified

noncomputable def certificates : Nat → Certificate
  | 0 => GrossXChunks.A000.P0
  | 1 => GrossXRankChunks.A002.P0
  | 2 => GrossXRankChunks.A003.P0
  | 3 => GrossXRankChunks.A005.P0
  | 4 => GrossXRankChunks.A006.P0
  | 5 => GrossXRankChunks.A015.P0
  | 6 => GrossXRankChunks.A432.P0
  | _ => GrossXRankChunks.A433.P0

theorem allChecked (r : Nat) (hr : r < 8) :
    checkCertificate GrossXFast.model (certificates r) 10
      (GrossXFast.model.columns (GrossXSymmetry.anchor r))
      (rankAllowed GrossXFast.model GrossXSymmetry.rank r (GrossXSymmetry.anchor r)) = true := by
  interval_cases r
  · exact GrossXChunks.A000.checked
  · exact GrossXRankChunks.A002.checked
  · exact GrossXRankChunks.A003.checked
  · exact GrossXRankChunks.A005.checked
  · exact GrossXRankChunks.A006.checked
  · exact GrossXRankChunks.A015.checked
  · exact GrossXRankChunks.A432.checked
  · exact GrossXRankChunks.A433.checked

theorem collapsed_lower :
    ∀ s, Valid GrossXFast.model.n s → Failure GrossXFast.model.effects s → 12 ≤ s.card :=
  GrossXSymmetry.distance12_of_eight_checks certificates allChecked

theorem lower : DistanceAtLeast grossX.model 12 :=
  transfer_lower_bound grossX.model GrossXFast.model.effects GrossXFast.model.n 12
    GrossXProjection.projection collapsed_lower

theorem exact_distance : ExactDistance grossX.model 12 := ⟨lower, grossX.distance_upper⟩

#print axioms collapsed_lower
#print axioms lower
#print axioms exact_distance
end LeanBB.GrossXCertified
