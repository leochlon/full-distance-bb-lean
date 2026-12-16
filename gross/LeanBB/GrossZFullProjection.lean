import LeanBB.GrossZFullProjectionChecks.B000
import LeanBB.GrossZFullProjectionChecks.B001
import LeanBB.GrossZFullProjectionChecks.B002
import LeanBB.GrossZFullProjectionChecks.B003
import LeanBB.GrossZFullProjectionChecks.B004
import LeanBB.GrossZFullProjectionChecks.B005
import LeanBB.GrossZFullProjectionChecks.B006
import LeanBB.GrossZFullProjectionChecks.B007
import LeanBB.GrossZFullProjectionChecks.B008
import LeanBB.GrossZFullProjectionChecks.B009
import LeanBB.GrossZFullProjectionChecks.B010
import LeanBB.GrossZFullProjectionChecks.B011
import LeanBB.GrossZFullProjectionChecks.B012
import LeanBB.GrossZFullProjectionChecks.B013
import LeanBB.GrossZFullProjectionChecks.B014
import LeanBB.GrossZFullProjectionChecks.B015
import LeanBB.GrossZFullProjectionChecks.B016
import LeanBB.GrossZFullProjectionChecks.B017
import LeanBB.GrossZFullProjectionChecks.B018
import LeanBB.GrossZFullProjectionChecks.B019
import LeanBB.GrossZFullProjectionChecks.B020
import LeanBB.GrossZFullProjectionChecks.B021
import LeanBB.GrossZFullProjectionChecks.B022
import LeanBB.GrossZFullProjectionChecks.B023
import LeanBB.GrossZFullProjectionChecks.B024
import LeanBB.GrossZFullProjectionChecks.B025
import LeanBB.GrossZFullProjectionChecks.B026
import LeanBB.GrossZFullProjectionChecks.B027
import LeanBB.GrossZFullProjectionChecks.B028
import LeanBB.GrossZFullProjectionChecks.B029
import LeanBB.GrossZFullProjectionChecks.B030
import LeanBB.GrossZFullProjectionChecks.B031
import LeanBB.GrossZFullProjectionChecks.B032
import LeanBB.GrossZFullProjectionChecks.B033
import LeanBB.GrossZFullProjectionChecks.B034
import LeanBB.GrossZFullProjectionChecks.B035
import LeanBB.GrossZFullProjectionChecks.B036
import LeanBB.GrossZFullProjectionChecks.B037
import LeanBB.GrossZFullProjectionChecks.B038
import LeanBB.GrossZFullProjectionChecks.B039
import LeanBB.GrossZFullProjectionChecks.B040
import LeanBB.GrossZFullProjectionChecks.B041
import LeanBB.GrossZFullProjectionChecks.B042
import LeanBB.GrossZFullProjectionChecks.B043
import LeanBB.GrossZFullProjectionChecks.B044
import LeanBB.GrossZFullProjectionChecks.B045
import LeanBB.GrossZFullProjectionChecks.B046
import LeanBB.GrossZFullProjectionChecks.B047
import LeanBB.GrossZFullProjectionChecks.B048
import LeanBB.GrossZFullProjectionChecks.B049
import LeanBB.GrossZFullProjectionChecks.B050
import LeanBB.GrossZFullProjectionChecks.B051
import LeanBB.GrossZFullProjectionChecks.B052
import LeanBB.GrossZFullProjectionChecks.B053
import LeanBB.GrossZFullProjectionChecks.B054
import LeanBB.GrossZFullProjectionChecks.B055
import LeanBB.GrossZFullProjectionChecks.B056
import LeanBB.GrossZFullProjectionChecks.B057
import LeanBB.GrossZFullProjectionChecks.B058
import LeanBB.GrossZFullProjectionChecks.B059
import LeanBB.GrossZFullProjectionChecks.B060
import LeanBB.GrossZFullProjectionChecks.B061
import LeanBB.GrossZFullProjectionChecks.B062
import LeanBB.GrossZFullProjectionChecks.B063
import LeanBB.GrossZFullProjectionChecks.B064
import LeanBB.GrossZFullProjectionChecks.B065
import LeanBB.GrossZFullProjectionChecks.B066
import LeanBB.GrossZFullProjectionChecks.B067
import LeanBB.GrossZFullProjectionChecks.B068
import LeanBB.GrossZFullProjectionChecks.B069
import LeanBB.GrossZFullProjectionChecks.B070
import LeanBB.GrossZFullProjectionChecks.B071
import LeanBB.GrossZFullProjectionChecks.B072
import LeanBB.GrossZFullProjectionChecks.B073
import LeanBB.GrossZFullProjectionChecks.B074
import LeanBB.GrossZFullProjectionChecks.B075
import LeanBB.GrossZFullProjectionChecks.B076
import LeanBB.GrossZFullProjectionChecks.B077
import LeanBB.GrossZFullProjectionChecks.B078
import LeanBB.GrossZFullProjectionChecks.B079
import LeanBB.GrossZFullProjectionChecks.B080
import LeanBB.GrossZFullProjectionChecks.B081
import LeanBB.GrossZFullProjectionChecks.B082
import LeanBB.GrossZFullProjectionChecks.B083
import LeanBB.GrossZFullProjectionChecks.B084
import LeanBB.GrossZFullProjectionChecks.B085
import LeanBB.GrossZFullProjectionChecks.B086
import Mathlib.Tactic.IntervalCases
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace LeanBB.GrossZFullProjection
theorem allBlocks (b : Nat) (hb : b < 87) :
    (List.range (min 512 (44352-b*512))).all (fun j => columnCheck (b*512+j)) = true := by
  interval_cases b
  · exact B000
  · exact B001
  · exact B002
  · exact B003
  · exact B004
  · exact B005
  · exact B006
  · exact B007
  · exact B008
  · exact B009
  · exact B010
  · exact B011
  · exact B012
  · exact B013
  · exact B014
  · exact B015
  · exact B016
  · exact B017
  · exact B018
  · exact B019
  · exact B020
  · exact B021
  · exact B022
  · exact B023
  · exact B024
  · exact B025
  · exact B026
  · exact B027
  · exact B028
  · exact B029
  · exact B030
  · exact B031
  · exact B032
  · exact B033
  · exact B034
  · exact B035
  · exact B036
  · exact B037
  · exact B038
  · exact B039
  · exact B040
  · exact B041
  · exact B042
  · exact B043
  · exact B044
  · exact B045
  · exact B046
  · exact B047
  · exact B048
  · exact B049
  · exact B050
  · exact B051
  · exact B052
  · exact B053
  · exact B054
  · exact B055
  · exact B056
  · exact B057
  · exact B058
  · exact B059
  · exact B060
  · exact B061
  · exact B062
  · exact B063
  · exact B064
  · exact B065
  · exact B066
  · exact B067
  · exact B068
  · exact B069
  · exact B070
  · exact B071
  · exact B072
  · exact B073
  · exact B074
  · exact B075
  · exact B076
  · exact B077
  · exact B078
  · exact B079
  · exact B080
  · exact B081
  · exact B082
  · exact B083
  · exact B084
  · exact B085
  · exact B086
theorem columnsVerified (i : Nat) (hi : i < 44352) : columnCheck i = true := by
  have hb : i / 512 < 87 := by omega
  have ho : i % 512 < min 512 (44352 - i / 512 * 512) := by omega
  have h := allBlocks (i / 512) hb
  simp only [List.all_eq_true] at h
  have h' := h (i % 512) (List.mem_range.mpr ho)
  have he : i / 512 * 512 + i % 512 = i := by omega
  simpa only [he] using h'

noncomputable def projection :
    ColumnProjection grossZ.model.faultCount GrossZSector.model.faultCount
      grossZ.model.effects GrossZSector.model.effects where
  syndrome := syndrome
  image := image
  related := by
    intro i hi
    have h := columnsVerified i hi
    cases he : image i with
    | none =>
      simp only [columnCheck, he, Bool.and_eq_true, beq_iff_eq] at h
      exact Prod.ext h.1 h.2
    | some j =>
      simp only [columnCheck, he, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩

#print axioms projection
end LeanBB.GrossZFullProjection
