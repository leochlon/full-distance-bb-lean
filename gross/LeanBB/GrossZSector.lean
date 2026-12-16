import LeanBB.LoadPair
import LeanBB.Projection
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace LeanBB.GrossZSector
noncomputable def cols : LookupTree (Nat × Nat) := lookupPairNatFromFile "source/grossZ_sector_columns.txt"
noncomputable def model : FaultModel where
  faultCount := 5760
  detectorCount := 936
  observableCount := 12
  column := cols.get
end LeanBB.GrossZSector
