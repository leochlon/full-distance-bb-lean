import TwoGross512.RawChecker
import LeanBB.LoadNat
import TwoGross512.CompactX
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
namespace TwoGross512.RawX
open LeanBB
noncomputable def rowImages : LookupTree Nat := lookupNatFromFile "source/X_row_images.txt"
end TwoGross512.RawX
