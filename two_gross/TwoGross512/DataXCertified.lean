import TwoGross512.SearchXA000.Root
import TwoGross512.SearchXA144.Root
set_option maxHeartbeats 0
namespace TwoGross512.DataXCertified
open LeanBB
noncomputable def certs (r : Nat) : Certificate := if r = 0 then SearchXA000.P0 else SearchXA144.P0
theorem allChecked (r : Nat) (hr : r < 2) : checkCertificate DataX.model (certs r) 16
    (DataX.model.columns (SymmetryX.anchor r)) (rankAllowed DataX.model SymmetryX.rank r (SymmetryX.anchor r)) = true := by
  have hcases : r = 0 ∨ r = 1 := by omega
  rcases hcases with rfl | rfl
  · exact SearchXA000.checked
  · exact SearchXA144.checked
theorem lower : ∀ s, Valid DataX.model.n s → Failure DataX.model.effects s → 18 ≤ s.card :=
  SymmetryX.distance18_of_two_checks certs allChecked
#print axioms lower
end TwoGross512.DataXCertified
