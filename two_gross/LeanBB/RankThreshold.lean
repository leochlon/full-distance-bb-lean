import LeanBB.Morphisms
import LeanBB.Threshold

set_option maxHeartbeats 0
namespace LeanBB

def rankAllowed (m : SearchModel) (rank : Nat → Nat) (r a : Nat) : Nat :=
  removeMask (indexMask ((List.range m.n).filter (fun j => r ≤ rank j))) (m.conflicts a)

theorem rankAllowed_bit (m : SearchModel) (rank : Nat → Nat) (r a j : Nat) :
    Nat.testBit (rankAllowed m rank r a) j =
      (decide (j < m.n ∧ r ≤ rank j) && !Nat.testBit (m.conflicts a) j) := by
  simp [rankAllowed, removeMask_bit, indexMask_bit, List.mem_filter, List.mem_range]

theorem checked_rank_threshold (m : SearchModel) (hm : SoundSearchModel m)
    (g : Bool → FailureMap m) (rank anchor : Nat → Nat) (words : Nat → List Bool)
    (rankCount : Nat)
    (rank_bound : ∀ i, i < m.n → rank i < rankCount)
    (generator_rank : ∀ b i, i < m.n → rank ((g b).index i) = rank i)
    (selected : ∀ i, i < m.n →
      act (fun b => (g b).index) (words i) i = anchor (rank i))
    (K : Nat) (certs : Nat → Certificate)
    (checks : ∀ r, r < rankCount →
      checkCertificate m (certs r) (K - 1) (m.columns (anchor r))
        (rankAllowed m rank r (anchor r)) = true) :
    ∀ s, Valid m.n s → Failure m.effects s → K < s.card := by
  classical
  intro s hv hf
  by_contra hbad
  have hsK : s.card ≤ K := by omega
  obtain ⟨t, ht, htcard⟩ := exists_minimum_failure hv hf
  have htnz := minimum_nonzero ht
  let P : Nat → Prop := fun r => ∃ i, i ∈ t ∧ rank i = r
  have hex : ∃ r, P r := by
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero htnz
    exact ⟨rank i, i, hi, rfl⟩
  obtain ⟨i, himem, hir⟩ := Nat.find_spec hex
  have hiv : i < m.n := ht.valid i himem
  have hrmin (y : Nat) (hy : y ∈ t) : rank i ≤ rank y := by
    have hh := Nat.find_min' hex (show P (rank y) from ⟨y, hy, rfl⟩)
    change rank i = Nat.find hex at hir
    omega
  let f := act (fun b => (g b).index) (words i)
  have htmap : MinimumFailure m.effects m.n (t.map f) := act_minimum g (words i) t ht
  have hamem : anchor (rank i) ∈ t.map f := by
    apply Multiset.mem_map.mpr
    exact ⟨i, himem, selected i hiv⟩
  have hav : anchor (rank i) < m.n := htmap.valid _ hamem
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hamem
  have ht' : MinimumFailure m.effects m.n ((anchor (rank i) ::ₘ 0) + u) := by
    simpa only [hu, Multiset.cons_add, zero_add] using htmap
  have hap : Permitted (rankAllowed m rank (rank i) (anchor (rank i))) u := by
    intro j hj
    have hjmem : j ∈ t.map f := by
      rw [hu]
      exact Multiset.mem_cons_of_mem hj
    have hjv := htmap.valid j hjmem
    obtain ⟨y, hy, hyj⟩ := Multiset.mem_map.mp hjmem
    have hrj : rank j = rank y := by
      rw [← hyj]
      exact act_rank g rank generator_rank (words i) y (ht.valid y hy)
    have hge : rank i ≤ rank j := by rw [hrj]; exact hrmin y hy
    have hc : Nat.testBit (m.conflicts (anchor (rank i))) j = false := by
      by_contra h
      have hh : Nat.testBit (m.conflicts (anchor (rank i))) j = true := by
        cases hb : Nat.testBit (m.conflicts (anchor (rank i))) j <;> simp_all
      exact minimum_no_pair ht' (anchor (rank i)) j
        (by simpa only [zero_add, Multiset.cons_add] using (pair_le_prefix (p := 0) hj))
        (hm.conflictCorrect _ hav j hjv hh)
    rw [rankAllowed_bit]
    simp [hjv, hge, hc]
  have hb : u.card ≤ K - 1 := by
    have htc : (t.map f).card ≤ K := by
      simpa only [Multiset.card_map] using le_trans htcard hsK
    rw [hu, Multiset.card_cons] at htc
    omega
  have hcheck := checks (rank i) (rank_bound i hiv)
  have hcheck' : checkCertificate m (certs (rank i)) (K - 1)
      (effect m.effects (anchor (rank i) ::ₘ 0))
      (rankAllowed m rank (rank i) (anchor (rank i))) = true := by
    simpa [effect, SearchModel.effects] using hcheck
  exact checkCertificate_sound m hm (certs (rank i)) (K - 1)
    (anchor (rank i) ::ₘ 0) u (rankAllowed m rank (rank i) (anchor (rank i)))
    hcheck' ht' (by simp) hap hb

#print axioms checked_rank_threshold
end LeanBB
