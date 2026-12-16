import TwoGross512.RawChecker
import LeanBB.LoadNat
import TwoGross512.CompactZ
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
namespace TwoGross512.RawZ
open LeanBB
noncomputable def rowImages : LookupTree Nat := lookupNatFromFile "source/Z_row_images.txt"
end TwoGross512.RawZ
