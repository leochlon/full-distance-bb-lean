import PauliBridge.ProjectedTransfer
import LeanBB.GrossXProjectionData
import LeanBB.GrossZFullProjectionData

namespace PauliBridge.ReducedTargets
open LeanBB Concrete.Linear

/-- The earlier time-collapsed X model in the physical-export interface. -/
def xTarget : FaultModel where
  faultCount := GrossXFast.model.n
  column := GrossXFast.model.columns
  detectorCount := 144
  observableCount := 12

noncomputable def zTarget : FaultModel := GrossZSector.model

def syndromeMapOfHom (h : XorNat →+ XorNat) : SyndromeMap where
  apply := h
  zero := h.map_zero
  xor := h.map_add

def xProjection : SyndromeMap := syndromeMapOfHom GrossXProjection.syndrome
def zProjection : SyndromeMap := syndromeMapOfHom GrossZFullProjection.syndrome

theorem x_size : xTarget.faultCount = 576 := rfl
theorem z_size : zTarget.faultCount = 5760 := rfl

#print axioms xProjection
#print axioms zProjection
end PauliBridge.ReducedTargets
