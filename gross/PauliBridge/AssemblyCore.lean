import PauliBridge.FastCertificate

namespace PauliBridge.Dual
open LeanBB

@[simp] theorem contributions_append (a b : List LocalResponse) (fs : List Concrete.Fault) :
    contributions (a ++ b) fs = contributions a fs + contributions b fs := by
  simp only [contributions, List.map_append, List.sum_append]

/-- A checked block law can be composed with its next block after checking the
    complete boundary response, including every qubit and record coefficient. -/
theorem join_sound
    {a b : List Concrete.Op} {before leftAfter rightBefore after : PackedResponse QD RD}
    {leftRows rightRows : List LocalResponse}
    (left : ∀ fs s, evaluate leftAfter.sem (Concrete.run fs a s) =
      evaluate before.sem s + contributions leftRows fs)
    (right : ∀ fs s, evaluate after.sem (Concrete.run fs b s) =
      evaluate rightBefore.sem s + contributions rightRows fs)
    (boundary : leftAfter = rightBefore)
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate after.sem (Concrete.run fs (a ++ b) s) =
      evaluate before.sem s + contributions (leftRows ++ rightRows) fs := by
  rw [Concrete.run_append, right, ← boundary, left, contributions_append, add_assoc]

/-- A final zero coefficient table reads exactly the raw detector/logical
    fields. The initial frame is zero, so no initial-state premise remains. -/
theorem readout_of_sound
    {ops : List Concrete.Op} {before after : PackedResponse QD RD}
    {rows : List LocalResponse}
    (sound : ∀ fs s, evaluate after.sem (Concrete.run fs ops s) =
      evaluate before.sem s + contributions rows fs)
    (finalState : after = PackedResponse.final QD RD)
    (fs : List Concrete.Fault) :
    output (Concrete.run fs ops Concrete.Linear.zero) = contributions rows fs := by
  have h := sound fs Concrete.Linear.zero
  rw [finalState, PackedResponse.final_sem, evaluate_final, evaluate_zero, zero_add] at h
  exact h

#print axioms join_sound
#print axioms readout_of_sound
end PauliBridge.Dual
