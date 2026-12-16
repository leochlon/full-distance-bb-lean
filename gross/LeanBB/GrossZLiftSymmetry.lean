import LeanBB.GrossZChoiceChecks.G0B000
import LeanBB.GrossZChoiceChecks.G0B001
import LeanBB.GrossZChoiceChecks.G0B002
import LeanBB.GrossZChoiceChecks.G0B003
import LeanBB.GrossZChoiceChecks.G0B004
import LeanBB.GrossZChoiceChecks.G0B005
import LeanBB.GrossZChoiceChecks.G0B006
import LeanBB.GrossZChoiceChecks.G0B007
import LeanBB.GrossZChoiceChecks.G0B008
import LeanBB.GrossZChoiceChecks.G0B009
import LeanBB.GrossZChoiceChecks.G0B010
import LeanBB.GrossZChoiceChecks.G0B011
import LeanBB.GrossZChoiceChecks.G1B000
import LeanBB.GrossZChoiceChecks.G1B001
import LeanBB.GrossZChoiceChecks.G1B002
import LeanBB.GrossZChoiceChecks.G1B003
import LeanBB.GrossZChoiceChecks.G1B004
import LeanBB.GrossZChoiceChecks.G1B005
import LeanBB.GrossZChoiceChecks.G1B006
import LeanBB.GrossZChoiceChecks.G1B007
import LeanBB.GrossZChoiceChecks.G1B008
import LeanBB.GrossZChoiceChecks.G1B009
import LeanBB.GrossZChoiceChecks.G1B010
import LeanBB.GrossZChoiceChecks.G1B011
import Mathlib.Tactic.IntervalCases
set_option maxHeartbeats 0
namespace LeanBB.GrossZLiftSymmetry
theorem allBlocks (b : Bool) (k : Nat) (hk : k < 12) :
    (List.range (min 512 (5760-k*512))).all (fun j => generatorCheck b (k*512+j)) = true := by
  cases b
  · interval_cases k
    · exact G0B000
    · exact G0B001
    · exact G0B002
    · exact G0B003
    · exact G0B004
    · exact G0B005
    · exact G0B006
    · exact G0B007
    · exact G0B008
    · exact G0B009
    · exact G0B010
    · exact G0B011
  · interval_cases k
    · exact G1B000
    · exact G1B001
    · exact G1B002
    · exact G1B003
    · exact G1B004
    · exact G1B005
    · exact G1B006
    · exact G1B007
    · exact G1B008
    · exact G1B009
    · exact G1B010
    · exact G1B011
theorem columnsVerified (b : Bool) (i : Nat) (hi : i < 5760) : generatorCheck b i = true := by
  have hb : i / 512 < 12 := by omega
  have ho : i % 512 < min 512 (5760 - i / 512 * 512) := by omega
  have h := allBlocks b (i/512) hb
  simp only [List.all_eq_true] at h
  have hh := h (i%512) (List.mem_range.mpr ho)
  have he : i/512*512+i%512=i := by omega
  simpa only [he] using hh
noncomputable def generator (b : Bool) :
    ChoiceMap GrossZSector.model.faultCount GrossZSector.model.effects GrossZLift.cls GrossZLift.choices where
  index := index b
  onClass := onClass b
  detector := detector b
  valid := by
    intro i hi
    have h := columnsVerified b i hi
    simp only [generatorCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact h.1.1.1
  detectorCorrect := by
    intro i hi
    have h := columnsVerified b i hi
    simp only [generatorCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact h.1.1.2
  classCorrect := by
    intro i hi
    have h := columnsVerified b i hi
    simp only [generatorCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact h.1.2
  choiceCorrect := by
    intro i hi hmember
    have h := columnsVerified b i hi
    simp only [generatorCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have hc := h.2
    have hm : (GrossZLift.choices (GrossZLift.cls i)).contains i = true := List.contains_iff_mem.mpr hmember
    simp only [hm,Bool.not_true,Bool.false_or] at hc
    exact List.contains_iff_mem.mp hc
#print axioms generator
end LeanBB.GrossZLiftSymmetry
