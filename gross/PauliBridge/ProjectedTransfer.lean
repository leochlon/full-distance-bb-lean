import PauliBridge.PackedTransfer

namespace PauliBridge.Concrete.Linear
open LeanBB

/-- A detector projection must preserve XOR and zero. Logical observables
    remain unchanged, so an undetected logical failure survives projection. -/
structure SyndromeMap where
  apply : Nat → Nat
  zero : apply 0 = 0
  xor : ∀ a b, apply (a ^^^ b) = apply a ^^^ apply b

def SyndromeMap.effect (p : SyndromeMap) (e : Nat × Nat) : Nat × Nat :=
  (p.apply e.1, e.2)

@[simp] theorem SyndromeMap.effect_zero (p : SyndromeMap) :
    p.effect (0, 0) = (0, 0) := by simp [SyndromeMap.effect, p.zero]

theorem SyndromeMap.effect_xor (p : SyndromeMap) (a b : Nat × Nat) :
    p.effect (xorPair a b) = xorPair (p.effect a) (p.effect b) := by
  simp [SyndromeMap.effect, xorPair, p.xor]

theorem SyndromeMap.effect_sum (p : SyndromeMap) (xs : List (Nat × Nat)) :
    p.effect (sumEffects xs) = sumEffects (xs.map p.effect) := by
  induction xs with
  | nil => exact p.effect_zero
  | cons a xs ih =>
      simp only [sumEffects, List.map_cons, p.effect_xor, ih]

/-- Directly exporting a projected physical response can avoid constructing
    the much larger full detector model. A whole physical fault still maps
    to at most one target fault, and only a projected joint zero may be dropped.
    This proves a distance lower bound; it does not claim an exact raw export. -/
structure ProjectedFaultExport (ops : List Op) (dst : FaultModel) where
  projection : SyndromeMap
  image : Fault → Option Nat
  related : ∀ f, supported ops f = true →
    match image f with
    | none => projection.effect (singletonEffect ops f) = (0, 0)
    | some j => j < dst.faultCount ∧
        projection.effect (singletonEffect ops f) = dst.column j

theorem ProjectedFaultExport.valid (ex : ProjectedFaultExport ops dst)
    (fs : List Fault) (hs : ∀ f ∈ fs, supported ops f = true) :
    ValidFaults dst (fs.filterMap ex.image) := by
  intro j hj
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.mp hj
  have h := ex.related f (hs f hf)
  rw [he] at h
  exact h.1

theorem ProjectedFaultExport.sum_effects (ex : ProjectedFaultExport ops dst)
    (fs : List Fault) (hs : ∀ f ∈ fs, supported ops f = true) :
    sumEffects ((fs.filterMap ex.image).map dst.column) =
      sumEffects (fs.map (fun f => ex.projection.effect (singletonEffect ops f))) := by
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

theorem ProjectedFaultExport.effect (ex : ProjectedFaultExport ops dst)
    (fs : List Fault) (hv : PauliBridge.Concrete.valid ops fs) :
    totalEffect dst (fs.filterMap ex.image) =
      ex.projection.effect (readout (run fs ops zero)) := by
  rw [totalEffect_eq_sumEffects, ex.sum_effects fs hv.2,
    valid_effect_composition ops fs hv, ex.projection.effect_sum]
  simp only [List.map_map, Function.comp_def, singletonEffect]

theorem lower_of_projected_export (ops : List Op) (dst : FaultModel) (d : Nat)
    (ex : ProjectedFaultExport ops dst) (hd : DistanceAtLeast dst d)
    (fs : List Fault) (hf : PhysicalFailure ops fs) : d ≤ fs.length := by
  have hv := ex.valid fs hf.1.2
  have he := ex.effect fs hf.1
  have hm : UndetectedLogicalFailure dst (fs.filterMap ex.image) := by
    refine ⟨hv, ?_, ?_⟩
    · rw [he]
      change ex.projection.apply (readout (run fs ops zero)).1 = 0
      rw [hf.2.1, ex.projection.zero]
    · rw [he]
      exact hf.2.2
  exact Nat.le_trans (hd _ hm) (List.length_filterMap_le _ _)

#print axioms ProjectedFaultExport.effect
#print axioms lower_of_projected_export

end PauliBridge.Concrete.Linear
