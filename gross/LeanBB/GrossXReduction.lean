import LeanBB.GrossXSymmetry
import LeanBB.RankThreshold

namespace LeanBB.GrossXSymmetry

theorem eight_cases_suffice (K : Nat) (certs : Nat → Certificate)
    (checks : ∀ r, r < 8 →
      checkCertificate GrossXFast.model (certs r) (K - 1)
        (GrossXFast.model.columns (anchor r))
        (rankAllowed GrossXFast.model rank r (anchor r)) = true) :
    ∀ s, Valid GrossXFast.model.n s → Failure GrossXFast.model.effects s → K < s.card :=
  checked_rank_threshold GrossXFast.model GrossXFast.modelSound generator rank anchor
    (fun i => words.get i) 8 rank_bound generator_rank selected K certs checks

theorem distance12_of_eight_checks (certs : Nat → Certificate)
    (checks : ∀ r, r < 8 →
      checkCertificate GrossXFast.model (certs r) 10
        (GrossXFast.model.columns (anchor r))
        (rankAllowed GrossXFast.model rank r (anchor r)) = true) :
    ∀ s, Valid GrossXFast.model.n s → Failure GrossXFast.model.effects s → 12 ≤ s.card := by
  intro s hv hf
  have h := eight_cases_suffice 11 certs checks s hv hf
  omega

#print axioms eight_cases_suffice
#print axioms distance12_of_eight_checks
end LeanBB.GrossXSymmetry
