
import LeanBB.FastChecker
namespace LeanBB

theorem fast_branch {m : SearchModel} {i budget allowed : Nat}
    {sig : Nat × Nat} {take skip : Certificate}
    (hg : (i < m.n && 0 < budget && Nat.testBit allowed i) = true)
    (ht : checkFast m take (budget-1)
      (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
      (removeMask allowed (m.conflicts i)) = true)
    (hs : checkFast m skip budget sig (removeMask allowed (singleMask i)) = true) :
    checkFast m (.branch i take skip) budget sig allowed = true := by
  change ((i < m.n && 0 < budget && Nat.testBit allowed i) &&
    checkFast m take (budget-1)
      (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
      (removeMask allowed (m.conflicts i)) &&
    checkFast m skip budget sig (removeMask allowed (singleMask i))) = true
  rw [ht,hs]
  simpa only [Bool.and_true] using hg

end LeanBB
