import LeanBB.Checker
import LeanBB.BitSums
set_option maxHeartbeats 0
namespace LeanBB

def checkFast (m : SearchModel) (cert : Certificate)
    (budget : Nat) (sig : Nat × Nat) (allowed : Nat) : Bool :=
  match cert with
  | .closed => (sig.1 == 0 && sig.2 == 0) || (budget == 0 && sig.1 != 0)
  | .emptyRow r => r < m.m && Nat.testBit sig.1 r && (m.rowMasks r &&& allowed) == 0
  | .packing rs =>
      budget < rs.length &&
      rs.all (fun r => r < m.m && Nat.testBit sig.1 r) &&
      separated m.rowMasks allowed rs
  | .weighted ws D =>
      budget * D < weightValue ws sig.1 &&
      ws.all (fun rw => rw.1 < m.m) &&
      (comparePlanes (weightedPlanes m.rowMasks ws) D allowed).2 == 0
  | .branch i take skip =>
      i < m.n && 0 < budget && Nat.testBit allowed i &&
      checkFast m take (budget - 1)
        (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
        (removeMask allowed (m.conflicts i)) &&
      checkFast m skip budget sig (removeMask allowed (singleMask i))

theorem checkFast_impliesCheck (m : SearchModel) (hm : SoundSearchModel m)
    (cert : Certificate) (budget : Nat) (sig : Nat × Nat) (allowed : Nat)
    (h : checkFast m cert budget sig allowed = true) :
    checkCertificate m cert budget sig allowed = true := by
  induction cert generalizing budget sig allowed with
  | closed => exact h
  | emptyRow r => exact h
  | packing rs => exact h
  | weighted ws D =>
    simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at h
    simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨h.1.1, ?_⟩
    intro i hi
    have hin := List.mem_range.mp hi
    by_cases ha : Nat.testBit allowed i = true
    · have hb : weightValue ws (m.columns i).1 ≤ D :=
        weightedPlanes_bound m.rowMasks ws allowed D i (m.columns i).1
          (by
            intro r w hw
            exact hm.rowCorrect r (h.1.2 (r,w) hw) i hin)
          ha h.2
      simp [ha, hb]
    · have hf : Nat.testBit allowed i = false := by
        cases he : Nat.testBit allowed i <;> simp_all
      simp [hf]
  | branch i take skip iht ihs =>
    simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩,
      iht _ _ _ h.1.2⟩, ihs _ _ _ h.2⟩

#print axioms checkFast_impliesCheck

end LeanBB
