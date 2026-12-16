import TwoGross512.SearchZA000.Root
import TwoGross512.SearchZA144.Root
set_option maxHeartbeats 0
namespace TwoGross512.DataZCertified
open LeanBB
noncomputable def certs (r : Nat) : Certificate := if r = 0 then SearchZA000.P0 else SearchZA144.P0
theorem allChecked (r : Nat) (hr : r < 2) : checkCertificate DataZ.model (certs r) 16
    (DataZ.model.columns (SymmetryZ.anchor r)) (rankAllowed DataZ.model SymmetryZ.rank r (SymmetryZ.anchor r)) = true := by
  have hcases : r = 0 ∨ r = 1 := by omega
  rcases hcases with rfl | rfl
  · exact SearchZA000.checked
  · exact SearchZA144.checked
theorem lower : ∀ s, Valid DataZ.model.n s → Failure DataZ.model.effects s → 18 ≤ s.card :=
  SymmetryZ.distance18_of_two_checks certs allChecked
#print axioms lower
end TwoGross512.DataZCertified
