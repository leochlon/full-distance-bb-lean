import PauliBridge.PackedComposition

namespace PauliBridge.Concrete.Linear
open LeanBB

@[simp] theorem xorPair_zero (a : Nat × Nat) : xorPair a (0, 0) = a := by
  cases a; simp [xorPair]

@[simp] theorem zero_xorPair (a : Nat × Nat) : xorPair (0, 0) a = a := by
  cases a; simp [xorPair]

theorem xorPair_assoc (a b c : Nat × Nat) :
    xorPair (xorPair a b) c = xorPair a (xorPair b c) := by
  simp only [xorPair, Nat.xor_assoc]

theorem foldl_xorPair (xs : List (Nat × Nat)) (a : Nat × Nat) :
    xs.foldl xorPair a = xorPair a (sumEffects xs) := by
  induction xs generalizing a with
  | nil => simp [sumEffects]
  | cons x xs ih =>
      simp only [List.foldl_cons, sumEffects]
      rw [ih, xorPair_assoc]

theorem totalEffect_eq_sumEffects (m : FaultModel) (xs : List Nat) :
    totalEffect m xs = sumEffects (xs.map m.column) := by
  have h := foldl_xorPair (xs.map m.column) (0, 0)
  rw [zero_xorPair] at h
  simpa only [List.foldl_map, totalEffect, xorPair] using h

def singletonEffect (ops : List Op) (f : Fault) : Nat × Nat :=
  readout (run [f] ops zero)

/-- Every supported whole physical alternative must preserve the exact raw
    detector/logical bitsets and map to at most one destination column.
    Dropping a fault is permitted only when both bitsets are zero. -/
structure ExactFaultExport (ops : List Op) (dst : FaultModel) where
  image : Fault → Option Nat
  related : ∀ f, supported ops f = true →
    match image f with
    | none => singletonEffect ops f = (0, 0)
    | some j => j < dst.faultCount ∧ singletonEffect ops f = dst.column j

theorem ExactFaultExport.valid (ex : ExactFaultExport ops dst)
    (fs : List Fault) (hs : ∀ f ∈ fs, supported ops f = true) :
    ValidFaults dst (fs.filterMap ex.image) := by
  intro j hj
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.mp hj
  have h := ex.related f (hs f hf)
  rw [he] at h
  exact h.1

theorem ExactFaultExport.sum_effects (ex : ExactFaultExport ops dst)
    (fs : List Fault) (hs : ∀ f ∈ fs, supported ops f = true) :
    sumEffects ((fs.filterMap ex.image).map dst.column) =
      sumEffects (fs.map (singletonEffect ops)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hh := ex.related f (hs f (by simp))
      have ht : ∀ g ∈ fs, supported ops g = true := by
        intro g hg; exact hs g (by simp [hg])
      cases he : ex.image f with
      | none =>
          rw [he] at hh
          simp only [List.filterMap_cons, he, List.map_cons, sumEffects, hh]
          simpa only [zero_xorPair] using ih ht
      | some j =>
          rw [he] at hh
          simp only [List.filterMap_cons, he, List.map_cons, sumEffects, hh.2]
          rw [ih ht]

/-- The composition premise is proved for Concrete.run. The only remaining
    export obligation is singleton coverage, including whole correlated words. -/
theorem ExactFaultExport.effect (ex : ExactFaultExport ops dst)
    (fs : List Fault) (hv : PauliBridge.Concrete.valid ops fs) :
    totalEffect dst (fs.filterMap ex.image) = readout (run fs ops zero) := by
  rw [totalEffect_eq_sumEffects, ex.sum_effects fs hv.2, valid_effect_composition ops fs hv]
  rfl

def PhysicalFailure (ops : List Op) (fs : List Fault) : Prop :=
  valid ops fs ∧ (readout (run fs ops zero)).1 = 0 ∧
    (readout (run fs ops zero)).2 ≠ 0

theorem lower_of_export (ops : List Op) (dst : FaultModel) (d : Nat)
    (ex : ExactFaultExport ops dst) (hd : DistanceAtLeast dst d)
    (fs : List Fault) (hf : PhysicalFailure ops fs) : d ≤ fs.length := by
  have hv := ex.valid fs hf.1.2
  have he := ex.effect fs hf.1
  have hm : UndetectedLogicalFailure dst (fs.filterMap ex.image) := by
    refine ⟨hv, ?_, ?_⟩
    · rw [he]; exact hf.2.1
    · rw [he]; exact hf.2.2
  exact Nat.le_trans (hd _ hm) (List.length_filterMap_le _ _)

#print axioms ExactFaultExport.effect
#print axioms lower_of_export

end PauliBridge.Concrete.Linear
