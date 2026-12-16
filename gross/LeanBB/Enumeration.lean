import LeanBB.FastChecker
set_option maxHeartbeats 0
namespace LeanBB

inductive EnumCertificate where
  | base (cert : Certificate)
  | accept (pattern : Nat)
  | branch (column : Nat) (take skip : EnumCertificate)

def checkEnum (m : SearchModel) (patterns : Nat → List Nat) (count : Nat)
    (cert : EnumCertificate) (budget : Nat) (sig : Nat × Nat)
    (allowed : Nat) (chosen : List Nat) : Bool :=
  match cert with
  | .base c => checkFast m c budget sig allowed
  | .accept k =>
    k < count && sig.1 == 0 && sig.2 != 0 &&
      decide ((chosen : Multiset Nat) = (patterns k : Multiset Nat))
  | .branch i take skip =>
    i < m.n && 0 < budget && Nat.testBit allowed i &&
      checkEnum m patterns count take (budget - 1)
        (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
        (removeMask allowed (m.conflicts i)) (i :: chosen) &&
      checkEnum m patterns count skip budget sig
        (removeMask allowed (singleMask i)) chosen

theorem enum_branch {m : SearchModel} {patterns : Nat → List Nat} {count : Nat}
    {i budget allowed : Nat} {sig : Nat × Nat} {chosen : List Nat}
    {take skip : EnumCertificate}
    (guard : (i < m.n && 0 < budget && Nat.testBit allowed i) = true)
    (ht : checkEnum m patterns count take (budget - 1)
      (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
      (removeMask allowed (m.conflicts i)) (i :: chosen) = true)
    (hs : checkEnum m patterns count skip budget sig
      (removeMask allowed (singleMask i)) chosen = true) :
    checkEnum m patterns count (.branch i take skip) budget sig allowed chosen = true := by
  change (((i < m.n && 0 < budget && Nat.testBit allowed i) &&
    checkEnum m patterns count take (budget - 1)
      (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
      (removeMask allowed (m.conflicts i)) (i :: chosen)) &&
    checkEnum m patterns count skip budget sig (removeMask allowed (singleMask i)) chosen) = true
  rw [guard,ht,hs]
  rfl

theorem checkEnum_sound (m : SearchModel) (hm : SoundSearchModel m)
    (patterns : Nat → List Nat) (count : Nat) (cert : EnumCertificate)
    (budget : Nat) (chosen : List Nat) (s : Multiset Nat) (allowed : Nat)
    (hcheck : checkEnum m patterns count cert budget
      (effect m.effects (chosen : Multiset Nat)) allowed chosen = true)
    (hmin : MinimumFailure m.effects m.n ((chosen : Multiset Nat) + s))
    (hp : (chosen : Multiset Nat) ≠ 0) (ha : Permitted allowed s)
    (hb : s.card ≤ budget) :
    ∃ k, k < count ∧ (chosen : Multiset Nat) + s = (patterns k : Multiset Nat) := by
  induction cert generalizing budget chosen s allowed with
  | base c =>
    exact False.elim (checkCertificate_sound m hm c budget _ s allowed
      (checkFast_impliesCheck _ hm _ _ _ _ hcheck) hmin hp ha hb)
  | accept k =>
    simp only [checkEnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcheck
    have hf : Failure m.effects (chosen : Multiset Nat) := ⟨hcheck.1.1.2,hcheck.1.2⟩
    have hv : Valid m.n (chosen : Multiset Nat) := by
      intro i hi
      exact hmin.valid i (Multiset.mem_add.mpr (Or.inl hi))
    have hz : s = 0 := by
      by_contra hn
      have hc : 0 < s.card := by
        have hne := Multiset.card_eq_zero.not.mpr hn
        omega
      have hlt : (chosen : Multiset Nat).card < ((chosen : Multiset Nat) + s).card := by
        rw [Multiset.card_add]
        omega
      exact hmin.minimal _ hv hlt hf
    exact ⟨k,hcheck.1.1.1,by simpa only [hz,add_zero] using hcheck.2⟩
  | branch i take skip iht ihs =>
    simp only [checkEnum, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hin, hbudget⟩, hallow⟩, htake⟩, hskip⟩
    by_cases hi : i ∈ s
    · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hi
      have hmin' : MinimumFailure m.effects m.n (((i :: chosen : List Nat) : Multiset Nat) + s') := by
        simpa only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons] using hmin
      have hpermitted : Permitted (removeMask allowed (m.conflicts i)) s' := by
        intro j hj
        have hjin := hmin.valid j (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hj)))
        have hja := ha j (Multiset.mem_cons_of_mem hj)
        have hno : Nat.testBit (m.conflicts i) j = false := by
          by_contra hh
          have hy : Nat.testBit (m.conflicts i) j = true := by
            cases he : Nat.testBit (m.conflicts i) j <;> simp_all
          exact minimum_no_pair hmin i j (pair_le_prefix hj)
            (hm.conflictCorrect i hin j hjin hy)
        simp [removeMask_bit, hja, hno]
      have hsig : effect m.effects ((i :: chosen : List Nat) : Multiset Nat) =
          (Nat.xor (effect m.effects (chosen : Multiset Nat)).1 (m.columns i).1,
           Nat.xor (effect m.effects (chosen : Multiset Nat)).2 (m.columns i).2) := by
        rw [← Multiset.cons_coe,effect_cons]
        apply Prod.ext <;> exact Nat.xor_comm _ _
      have ht' : checkEnum m patterns count take (budget - 1)
          (effect m.effects ((i :: chosen : List Nat) : Multiset Nat))
          (removeMask allowed (m.conflicts i)) (i :: chosen) = true := by
        rw [hsig]
        exact htake
      have hh := iht (budget - 1) (i :: chosen) s' _ ht' hmin' (by simp)
        hpermitted (show s'.card ≤ budget - 1 by simpa using Nat.le_sub_one_of_lt (by simpa using hb))
      simpa only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons] using hh
    · have hpermitted : Permitted (removeMask allowed (singleMask i)) s := by
        intro j hj
        have hne : i ≠ j := by intro h; subst j; exact hi hj
        simp [removeMask_bit, singleMask_bit, ha j hj, hne]
      exact ihs budget chosen s _ hskip hmin hp hpermitted hb

#print axioms checkEnum_sound
end LeanBB
