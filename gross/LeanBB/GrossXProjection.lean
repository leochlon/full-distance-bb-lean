import LeanBB.GrossXProjectionChecks.B000
import LeanBB.GrossXProjectionChecks.B001
import LeanBB.GrossXProjectionChecks.B002
import LeanBB.GrossXProjectionChecks.B003
import LeanBB.GrossXProjectionChecks.B004
import LeanBB.GrossXProjectionChecks.B005
import LeanBB.GrossXProjectionChecks.B006
import LeanBB.GrossXProjectionChecks.B007
import LeanBB.GrossXProjectionChecks.B008
import LeanBB.GrossXProjectionChecks.B009
import LeanBB.GrossXProjectionChecks.B010
import LeanBB.GrossXProjectionChecks.B011
import LeanBB.GrossXProjectionChecks.B012
import LeanBB.GrossXProjectionChecks.B013
import LeanBB.GrossXProjectionChecks.B014
import LeanBB.GrossXProjectionChecks.B015
import LeanBB.GrossXProjectionChecks.B016
import LeanBB.GrossXProjectionChecks.B017
import LeanBB.GrossXProjectionChecks.B018
import LeanBB.GrossXProjectionChecks.B019
import LeanBB.GrossXProjectionChecks.B020
import LeanBB.GrossXProjectionChecks.B021
import LeanBB.GrossXProjectionChecks.B022
import LeanBB.GrossXProjectionChecks.B023
import LeanBB.GrossXProjectionChecks.B024
import LeanBB.GrossXProjectionChecks.B025
import LeanBB.GrossXProjectionChecks.B026
import LeanBB.GrossXProjectionChecks.B027
import LeanBB.GrossXProjectionChecks.B028
import LeanBB.GrossXProjectionChecks.B029
import LeanBB.GrossXProjectionChecks.B030
import LeanBB.GrossXProjectionChecks.B031
import LeanBB.GrossXProjectionChecks.B032
import LeanBB.GrossXProjectionChecks.B033
import LeanBB.GrossXProjectionChecks.B034
import LeanBB.GrossXProjectionChecks.B035
import LeanBB.GrossXProjectionChecks.B036
import LeanBB.GrossXProjectionChecks.B037
import LeanBB.GrossXProjectionChecks.B038
import LeanBB.GrossXProjectionChecks.B039
import LeanBB.GrossXProjectionChecks.B040
import LeanBB.GrossXProjectionChecks.B041
import LeanBB.GrossXProjectionChecks.B042
import LeanBB.GrossXProjectionChecks.B043
import LeanBB.GrossXProjectionChecks.B044
import LeanBB.GrossXProjectionChecks.B045
import LeanBB.GrossXProjectionChecks.B046
import LeanBB.GrossXProjectionChecks.B047
import LeanBB.GrossXProjectionChecks.B048
import LeanBB.GrossXProjectionChecks.B049
import LeanBB.GrossXProjectionChecks.B050
import LeanBB.GrossXProjectionChecks.B051
import LeanBB.GrossXProjectionChecks.B052
import LeanBB.GrossXProjectionChecks.B053
import LeanBB.GrossXProjectionChecks.B054
import LeanBB.GrossXProjectionChecks.B055
import LeanBB.GrossXProjectionChecks.B056
import LeanBB.GrossXProjectionChecks.B057
import LeanBB.GrossXProjectionChecks.B058
import LeanBB.GrossXProjectionChecks.B059
import LeanBB.GrossXProjectionChecks.B060
import LeanBB.GrossXProjectionChecks.B061
import LeanBB.GrossXProjectionChecks.B062
import LeanBB.GrossXProjectionChecks.B063
import LeanBB.GrossXProjectionChecks.B064
import LeanBB.GrossXProjectionChecks.B065
import LeanBB.GrossXProjectionChecks.B066
import LeanBB.GrossXProjectionChecks.B067
import LeanBB.GrossXProjectionChecks.B068
import LeanBB.GrossXProjectionChecks.B069
import LeanBB.GrossXProjectionChecks.B070
import LeanBB.GrossXProjectionChecks.B071
import LeanBB.GrossXProjectionChecks.B072
import LeanBB.GrossXProjectionChecks.B073
import LeanBB.GrossXProjectionChecks.B074
import LeanBB.GrossXProjectionChecks.B075
import LeanBB.GrossXProjectionChecks.B076
import LeanBB.GrossXProjectionChecks.B077
import LeanBB.GrossXProjectionChecks.B078
import LeanBB.GrossXProjectionChecks.B079
import LeanBB.GrossXProjectionChecks.B080
import LeanBB.GrossXProjectionChecks.B081
import LeanBB.GrossXProjectionChecks.B082
import LeanBB.GrossXProjectionChecks.B083
import LeanBB.GrossXProjectionChecks.B084
import LeanBB.GrossXProjectionChecks.B085
import LeanBB.GrossXProjectionChecks.B086
import Mathlib.Tactic.IntervalCases
set_option maxHeartbeats 0
namespace LeanBB.GrossXProjection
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
    ColumnProjection grossX.model.faultCount GrossXFast.model.n
      grossX.model.effects GrossXFast.model.effects where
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
end LeanBB.GrossXProjection
