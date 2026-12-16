import TwoGross512.RawXBlocks.B0000
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
namespace TwoGross512.NegativeControls
open LeanBB
def sample := RawX.B0000.columns.get 0
def image := RawX.B0000.image.get 0
theorem logical_tamper_rejected :
  sparseColumnCheck 15552 12 RawX.rowImages.get CompactX.model
    (sample.1, Nat.xor sample.2 1) image = false := by decide +kernel
theorem detector_tamper_rejected :
  sparseColumnCheck 15552 12 RawX.rowImages.get CompactX.model
    (46 :: sample.1, sample.2) image = false := by decide +kernel
theorem out_of_range_image_rejected :
  sparseColumnCheck 15552 12 RawX.rowImages.get CompactX.model sample
    (some 1584) = false := by decide +kernel
#print axioms logical_tamper_rejected
#print axioms detector_tamper_rejected
#print axioms out_of_range_image_rejected
end TwoGross512.NegativeControls
