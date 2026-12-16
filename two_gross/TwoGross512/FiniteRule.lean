import TwoGross512.LocalCost

set_option maxHeartbeats 0
namespace TwoGross512
open LeanBB

def mask6 (e : Nat) : Nat := Nat.land e 63

theorem mask6_lt (e : Nat) : mask6 e < 64 := by
  have h : Nat.land e 63 ≤ 63 := Nat.and_le_right
  unfold mask6
  omega

def repCheck (n : Nat) (target : Nat → Effect) (hom : XorNat →+ Effect)
    (rep : Nat → List Nat) (e : Nat) : Bool :=
  (rep e).all (fun j => j < n) &&
  ((effect target (rep e : Multiset Nat)).1 : Nat) == ((hom e).1 : Nat) &&
  ((effect target (rep e : Multiset Nat)).2 : Nat) == ((hom e).2 : Nat) &&
  (rep e).length ≤ 3

def ruleCheck (n : Nat) (target : Nat → Effect) (hom : XorNat →+ Effect)
    (rep : Nat → List Nat) (allowed : List Signature) : Bool :=
  (List.range 64).all (repCheck n target hom rep) &&
  (rep 0).length == 0 &&
  allowed.all (fun a => a.2 != 0 || (rep (mask6 a.1)).length ≤ 1) &&
  allowed.all (fun a => allowed.all (fun b =>
    (a.2 ^^^ b.2) != 0 || (rep (mask6 (a.1 ^^^ b.1))).length ≤ 2))

theorem repCheck_sound (n : Nat) (target : Nat → Effect) (hom : XorNat →+ Effect)
    (rep : Nat → List Nat) (e : Nat)
    (h : repCheck n target hom rep e = true) :
    Valid n (rep e : Multiset Nat) ∧
      effect target (rep e : Multiset Nat) = hom e ∧ (rep e).length ≤ 3 := by
  simp only [repCheck, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, Prod.ext h.1.1.2 h.1.2, h.2⟩
  intro i hi
  exact h.1.1.1 i (by simpa using hi)

def makeRule (n : Nat) (target : Nat → Effect) (rawHom : XorNat →+ Effect)
    (rawRep : Nat → List Nat) (allowed : List Signature)
    (checked : ruleCheck n target rawHom rawRep allowed = true) : LocalRule n target where
  allowed := allowed
  hom := rawHom.comp (maskHom 63)
  rep := fun e => (rawRep (mask6 e) : Multiset Nat)
  valid := by
    intro e
    have h := checked
    simp only [ruleCheck, Bool.and_eq_true, List.all_eq_true] at h
    exact (repCheck_sound n target rawHom rawRep (mask6 e)
      (h.1.1.1 _ (List.mem_range.mpr (mask6_lt e)))).1
  related := by
    intro e
    have h := checked
    simp only [ruleCheck, Bool.and_eq_true, List.all_eq_true] at h
    exact (repCheck_sound n target rawHom rawRep (mask6 e)
      (h.1.1.1 _ (List.mem_range.mpr (mask6_lt e)))).2.1
  zero := by
    have h := checked
    simp only [ruleCheck, Bool.and_eq_true, beq_iff_eq] at h
    simpa [mask6] using h.1.1.2
  maxCost := by
    intro e
    have h := checked
    simp only [ruleCheck, Bool.and_eq_true, List.all_eq_true] at h
    exact (repCheck_sound n target rawHom rawRep (mask6 e)
      (h.1.1.1 _ (List.mem_range.mpr (mask6_lt e)))).2.2
  single := by
    intro a ha hf
    have h := checked
    simp only [ruleCheck, Bool.and_eq_true, List.all_eq_true] at h
    have hsingle := h.1.2 a ha
    simpa [hf] using hsingle
  pair := by
    intro a ha b hb hf
    have h := checked
    simp only [ruleCheck, Bool.and_eq_true, List.all_eq_true] at h
    have hp := h.2 a ha b hb
    simpa [hf] using hp

#print axioms makeRule
end TwoGross512
