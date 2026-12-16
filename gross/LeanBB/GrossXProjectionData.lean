import LeanBB.LoadLookup
import LeanBB.Projection
import LeanBB.grossXModel
import LeanBB.GrossXFast
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
namespace LeanBB.GrossXProjection
def joined : XorNat →+ XorNat := shiftRightHom 0 + shiftRightHom 288 + shiftRightHom 576 + shiftRightHom 864 + shiftRightHom 1152 + shiftRightHom 1440
def syndrome : XorNat →+ XorNat := (maskHom 4722366482869645213695).comp (joined + shiftRightHom 1656) + ((maskHom 22300745198530623141530995906165491860766720).comp (shiftRightHom 72)).comp joined
noncomputable def imageTree : LookupTree (Option Nat) := lookupOptionNatFromFile "source/grossX_image.txt"
noncomputable def image (i : Nat) : Option Nat := imageTree.get i
noncomputable def columnCheck (i : Nat) : Bool :=
  let src := grossX.model.column i
  let h : Nat := syndrome src.1
  match image i with
  | none => h == 0 && src.2 == 0
  | some j => j < GrossXFast.model.n && h == (GrossXFast.model.columns j).1 &&
      src.2 == (GrossXFast.model.columns j).2
end LeanBB.GrossXProjection
