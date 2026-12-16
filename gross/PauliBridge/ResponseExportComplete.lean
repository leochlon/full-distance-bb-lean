import PauliBridge.ResponseExport
import PauliBridge.AssemblyKeys

namespace PauliBridge.ResponseExport
open LeanBB
open Concrete.Linear
open Dual

@[simp] theorem response_apply_zero (r : LocalResponse) : r.apply 0 = 0 := by
  simp [LocalResponse.apply]

@[simp] theorem contributions_cons (r : LocalResponse) (rows : List LocalResponse)
    (fs : List Concrete.Fault) :
    contributions (r :: rows) fs = r.apply (Concrete.choice fs r.location) + contributions rows fs := rfl

theorem response_singleton (r : LocalResponse) (f : Concrete.Fault) :
    r.apply (Concrete.choice [f] r.location) =
      if r.location = f.location then r.apply f.pauli else 0 := by
  rw [choice_cons, choice_nil]
  by_cases h : r.location = f.location
  · simp [h]
  · simp [h, Ne.symm h]

theorem contributions_singleton_absent (rows : List LocalResponse) (f : Concrete.Fault)
    (absent : f.location ∉ rows.map LocalResponse.location) : contributions rows [f] = 0 := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
      have hn : f.location ≠ r.location ∧ f.location ∉ rows.map LocalResponse.location := by
        simpa only [List.map_cons, List.mem_cons, not_or] using absent
      rw [contributions_cons, response_singleton, if_neg (Ne.symm hn.1), zero_add]
      exact ih hn.2

theorem contributions_singleton (rows : List LocalResponse) (f : Concrete.Fault)
    (distinct : (rows.map LocalResponse.location).Nodup)
    (r : LocalResponse) (member : r ∈ rows) (location : r.location = f.location) :
    contributions rows [f] = r.apply f.pauli := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
      have hd : head.location ∉ tail.map LocalResponse.location ∧
          (tail.map LocalResponse.location).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using distinct
      rcases List.mem_cons.mp member with he | ht
      · subst r
        have ha : f.location ∉ tail.map LocalResponse.location := location ▸ hd.1
        rw [contributions_cons, response_singleton, if_pos location,
          contributions_singleton_absent tail f ha, add_zero]
      · have hn : head.location ≠ f.location := by
          intro he
          apply hd.1
          exact List.mem_map.mpr ⟨r, ht, location.trans he.symm⟩
        rw [contributions_cons, response_singleton, if_neg hn, zero_add]
        exact ih hd.2 ht

theorem singleton_from_responses
    (ops : List Concrete.Op) (rows : List LocalResponse)
    (readout : ∀ fs, output (Concrete.run fs ops Concrete.Linear.zero) = contributions rows fs)
    (distinct : (rows.map LocalResponse.location).Nodup)
    (f : Concrete.Fault) (r : LocalResponse) (member : r ∈ rows)
    (location : r.location = f.location) : singletonEffect ops f = r.apply f.pauli := by
  change output (Concrete.run [f] ops Concrete.Linear.zero) = _
  rw [readout [f]]
  exact contributions_singleton rows f distinct r member location

/-- Exact coverage of every allowed whole response word, together with checked
    noise keys and unique physical locations, constructs the physical export.
    Choosing column labels is classical; all column equalities are proved by
    the supplied finite checks. -/
noncomputable def projectedFromResponses
    (projection : SyndromeMap) (dst : FaultModel)
    (ops : List Concrete.Op) (rows : List LocalResponse)
    (readout : ∀ fs, output (Concrete.run fs ops Concrete.Linear.zero) = contributions rows fs)
    (keys : responseKeys rows = noiseKeys ops)
    (distinct : (rows.map LocalResponse.location).Nodup)
    (covered : ∀ row ∈ rows, Covers projection dst row) : ProjectedFaultExport ops dst := by
  classical
  have existsImage : ∀ f, Concrete.supported ops f = true →
      ∃ image, Related dst (projection.effect (singletonEffect ops f)) image := by
    intro f supported
    obtain ⟨r, member, location, allowed⟩ :=
      (supported_iff_response ops rows keys f).mp supported
    rw [singleton_from_responses ops rows readout distinct f r member location]
    exact covered r member f.pauli allowed
  let image : Concrete.Fault → Option Nat := fun f =>
    if h : Concrete.supported ops f = true then Classical.choose (existsImage f h) else none
  refine ⟨projection, image, ?_⟩
  intro f hf
  change Related dst (projection.effect (singletonEffect ops f)) (image f)
  dsimp only [image]
  rw [dif_pos hf]
  exact Classical.choose_spec (existsImage f hf)

#print axioms contributions_singleton
#print axioms projectedFromResponses
end PauliBridge.ResponseExport
