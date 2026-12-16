import Mathlib.Data.Nat.Find
import LeanBB.Checker

set_option maxHeartbeats 0
namespace LeanBB

theorem exists_minimum_failure {c : Nat → Effect} {n : Nat} {s : Multiset Nat}
    (hv : Valid n s) (hf : Failure c s) :
    ∃ t, MinimumFailure c n t ∧ t.card ≤ s.card := by
  classical
  let P : Nat → Prop := fun k => ∃ t, Valid n t ∧ Failure c t ∧ t.card = k
  have hex : ∃ k, P k := ⟨s.card, s, hv, hf, rfl⟩
  obtain ⟨t, htv, htf, htc⟩ := Nat.find_spec hex
  refine ⟨t, ⟨htv, htf, ?_⟩, ?_⟩
  · intro u huv hlt huf
    exact Nat.find_min hex (by omega) ⟨u, huv, huf, rfl⟩
  · have hh := Nat.find_min' hex (show P s.card from ⟨s,hv,hf,rfl⟩)
    omega

theorem minimum_nonzero {c : Nat → Effect} {n : Nat} {s : Multiset Nat}
    (hm : MinimumFailure c n s) : s ≠ 0 := by
  intro hs
  have hf := hm.failure.2
  simp [hs, effect] at hf

theorem checked_threshold (m : SearchModel) (hm : SoundSearchModel m)
    (K : Nat) (certs : Nat → Certificate)
    (hchecks : ∀ i, i < m.n →
      checkCertificate m (certs i) (K - 1) (m.columns i) (initialAllowed m i) = true) :
    ∀ s, Valid m.n s → Failure m.effects s → K < s.card := by
  classical
  intro s hv hf
  by_contra hbad
  have hsK : s.card ≤ K := by omega
  obtain ⟨t, ht, htcard⟩ := exists_minimum_failure hv hf
  have htnz := minimum_nonzero ht
  have hex : ∃ i, i ∈ t := Multiset.exists_mem_of_ne_zero htnz
  let i := Nat.find hex
  have himem : i ∈ t := Nat.find_spec hex
  have hiv : i < m.n := ht.valid i himem
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem himem
  have ht' : MinimumFailure m.effects m.n ((i ::ₘ 0) + u) := by
    simpa only [hu, Multiset.cons_add, zero_add] using ht
  have hap : Permitted (initialAllowed m i) u := by
    intro j hj
    have hjmem : j ∈ t := by rw [hu]; exact Multiset.mem_cons_of_mem hj
    have hjv := ht.valid j hjmem
    have hle : i ≤ j := Nat.find_min' hex hjmem
    have hne : i ≠ j := by
      intro heq
      subst j
      apply minimum_no_pair ht' i i (by simpa only [zero_add, Multiset.cons_add] using (pair_le_prefix (p := 0) hj))
      apply Or.inl
      apply Prod.ext <;> exact Nat.xor_self _
    have hc : Nat.testBit (m.conflicts i) j = false := by
      by_contra h
      have hh : Nat.testBit (m.conflicts i) j = true := by
        cases hb : Nat.testBit (m.conflicts i) j <;> simp_all
      exact minimum_no_pair ht' i j (by simpa only [zero_add, Multiset.cons_add] using (pair_le_prefix (p := 0) hj))
        (hm.conflictCorrect i hiv j hjv hh)
    rw [initialAllowed_bit]
    simp [hjv, show i < j by omega, hc]
  have hb : u.card ≤ K - 1 := by
    have htc := htcard
    rw [hu, Multiset.card_cons] at htc
    omega
  have hcheck := hchecks i hiv
  have hcheck' : checkCertificate m (certs i) (K - 1)
      (effect m.effects (i ::ₘ 0)) (initialAllowed m i) = true := by
    simpa [effect, SearchModel.effects] using hcheck
  exact checkCertificate_sound m hm (certs i) (K - 1) (i ::ₘ 0) u
    (initialAllowed m i) hcheck' ht' (by simp) hap hb

#print axioms checked_threshold
end LeanBB
