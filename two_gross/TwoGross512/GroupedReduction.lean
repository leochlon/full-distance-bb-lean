import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import TwoGross512.LocalCost

set_option maxHeartbeats 0
namespace TwoGross512
open LeanBB

theorem partition_sum (owner : Nat → Nat) (count : Nat) (s : Multiset Nat)
    (cover : ∀ i ∈ s, owner i < count) :
    (∑ o ∈ Finset.range count, s.filter (fun i => owner i = o)) = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have hi := cover i (by simp)
    have hs : ∀ j ∈ s, owner j < count := fun j hj => cover j (by simp [hj])
    have split (o : Nat) :
        (i ::ₘ s).filter (fun j => owner j = o) =
        (if owner i = o then (i ::ₘ 0) else 0) + s.filter (fun j => owner j = o) := by
      by_cases h : owner i = o <;> simp [h]
    simp_rw [split]
    rw [Finset.sum_add_distrib, ih hs]
    simp [hi]

theorem filtered_effect_eq (source : Nat → Effect) (owner : Nat → Nat) (o n : Nat)
    (f : Effect →+ XorNat) (s : Multiset Nat) (valid : Valid n s)
    (outside : ∀ i, i < n → owner i ≠ o → f (source i) = 0) :
    f (effect source (s.filter (fun i => owner i = o))) = f (effect source s) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have hi := valid i (by simp)
    have hs : Valid n s := fun j hj => valid j (by simp [hj])
    by_cases h : owner i = o
    · simp [h, effect_cons, ih hs]
    · simp [h, effect_cons, outside i hi h, ih hs]

theorem grouped_reduce (source target : Nat → Effect) (sourceN targetN count : Nat)
    (owner : Nat → Nat) (dataMap : Effect →+ Effect) (flags : Nat → Effect →+ XorNat)
    (owner_bound : ∀ i, i < sourceN → owner i < count)
    (outside : ∀ o, o < count → ∀ i, i < sourceN →
      owner i ≠ o → flags o (source i) = 0)
    (reduceBlock : ∀ o, o < count → ∀ s, Valid sourceN s →
      (∀ i ∈ s, owner i = o) → flags o (effect source s) = 0 →
      ∃ t, Valid targetN t ∧ effect target t = dataMap (effect source s) ∧ t.card ≤ s.card)
    (s : Multiset Nat) (valid : Valid sourceN s)
    (silent : ∀ o, o < count → flags o (effect source s) = 0) :
    ∃ t, Valid targetN t ∧ effect target t = dataMap (effect source s) ∧ t.card ≤ s.card := by
  classical
  let piece (o : Nat) := s.filter (fun i => owner i = o)
  have partition : (∑ o ∈ Finset.range count, piece o) = s :=
    partition_sum owner count s (fun i hi => owner_bound i (valid i hi))
  have per : ∀ o, ∃ t : Multiset Nat, o < count →
      Valid targetN t ∧ effect target t = dataMap (effect source (piece o)) ∧
        t.card ≤ (piece o).card := by
    intro o
    by_cases ho : o < count
    · have hv : Valid sourceN (piece o) := by
        intro i hi
        exact valid i (Multiset.mem_filter.mp hi).1
      have same : ∀ i ∈ piece o, owner i = o := by
        intro i hi
        exact (Multiset.mem_filter.mp hi).2
      have quiet : flags o (effect source (piece o)) = 0 := by
        rw [show flags o (effect source (piece o)) = flags o (effect source s) from
          filtered_effect_eq source owner o sourceN (flags o) s valid (outside o ho)]
        exact silent o ho
      obtain ⟨t, ht⟩ := reduceBlock o ho (piece o) hv same quiet
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => False.elim (ho h)⟩
  choose t ht using per
  refine ⟨∑ o ∈ Finset.range count, t o, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨o, ho, himem⟩ := Multiset.mem_sum.mp hi
    exact (ht o (Finset.mem_range.mp ho)).1 i himem
  · change effectMap target (∑ o ∈ Finset.range count, t o) =
      dataMap (effectMap source s)
    rw [map_sum]
    calc
      (∑ o ∈ Finset.range count, effectMap target (t o)) =
          ∑ o ∈ Finset.range count, dataMap (effectMap source (piece o)) := by
            apply Finset.sum_congr rfl
            intro o ho
            exact (ht o (Finset.mem_range.mp ho)).2.1
      _ = dataMap (effectMap source (∑ o ∈ Finset.range count, piece o)) := by
            simp only [map_sum]
      _ = dataMap (effectMap source s) := by rw [partition]
  · calc
      (∑ o ∈ Finset.range count, t o).card =
          ∑ o ∈ Finset.range count, (t o).card := by simp
      _ ≤ ∑ o ∈ Finset.range count, (piece o).card :=
            Finset.sum_le_sum (fun o ho => (ht o (Finset.mem_range.mp ho)).2.2)
      _ = (∑ o ∈ Finset.range count, piece o).card := by simp
      _ = s.card := by rw [partition]

#print axioms grouped_reduce
end TwoGross512
