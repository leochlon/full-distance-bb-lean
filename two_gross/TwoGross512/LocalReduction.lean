import TwoGross512.GroupedReduction

set_option maxHeartbeats 0
namespace TwoGross512
open LeanBB

theorem map_effect_as_hom (source : Nat → Effect) (f : Effect →+ Effect)
    (hom : XorNat →+ Effect) (payload : Nat → XorNat) (s : Multiset Nat)
    (related : ∀ i ∈ s, f (source i) = hom (payload i)) :
    f (effect source s) = hom (valueMap payload s) := by
  induction s using Multiset.induction_on with
  | empty => simp [valueMap]
  | @cons i s ih =>
    have hi := related i (by simp)
    have hs : ∀ j ∈ s, f (source j) = hom (payload j) := fun j hj => related j (by simp [hj])
    simp only [effect_cons, map_add, hi, ih hs]
    have hv : valueMap payload (i ::ₘ s) = payload i + valueMap payload s := by
      simp [valueMap]
    rw [hv]
    exact (map_add hom _ _).symm

theorem LocalRule.reduce_block {n : Nat} {target : Nat → Effect}
    (rule : LocalRule n target) (source : Nat → Effect)
    (dataMap : Effect →+ Effect) (flagMap : Effect →+ XorNat)
    (signature : Nat → Signature) (s : Multiset Nat)
    (allowed : ∀ i ∈ s, signature i ∈ rule.allowed)
    (data_related : ∀ i ∈ s, dataMap (source i) = rule.hom (signature i).1)
    (flag_related : ∀ i ∈ s, flagMap (source i) = (signature i).2)
    (quiet : flagMap (effect source s) = 0) :
    ∃ t, Valid n t ∧ effect target t = dataMap (effect source s) ∧ t.card ≤ s.card := by
  let signatures := s.map signature
  have ha : ∀ a ∈ signatures, a ∈ rule.allowed := by
    intro a hm
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hm
    exact allowed i hi
  have hf : sigFlag signatures = 0 := by
    have h := map_effect_eq source flagMap (fun i => ((signature i).2 : XorNat)) s flag_related
    have eqsum : valueMap (fun i => ((signature i).2 : XorNat)) s = sigFlag signatures := by
      simp only [valueMap, sigFlag, signatures, Multiset.map_map, Function.comp_def,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [eqsum, quiet] at h
    exact h.symm
  have hd : dataMap (effect source s) = rule.hom (sigData signatures) := by
    have h := map_effect_as_hom source dataMap rule.hom
      (fun i => ((signature i).1 : XorNat)) s data_related
    simpa only [valueMap, sigData, signatures, Multiset.map_map, Function.comp_def,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h
  refine ⟨rule.rep (sigData signatures), rule.valid _, (rule.related _).trans hd.symm, ?_⟩
  have hcost := rule.group_cost signatures ha hf
  simpa only [signatures, Multiset.card_map] using hcost

#print axioms LocalRule.reduce_block
end TwoGross512
