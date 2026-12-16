import PauliBridge.CouplingReferenceStep

namespace PauliBridge.Coupling
open LeanBB
noncomputable section

theorem referenceCheck_propagates (ops : List (ReferenceOp (2^QD) (2^RD)))
    (after : Dual.PackedResponse QD RD) :
    (referenceCheck ops after).2 = true →
    ∀ (ms : List Bool) (v : State (2^QD)),
      FlowInvariant (referenceCheck ops after).1.sem v →
      FlowInvariant after.sem (run [] (ops.map ReferenceOp.physical) ms v) := by
  induction ops with
  | nil => intro _ ms v hv; exact hv
  | cons op ops ih =>
      intro hgood ms v hv
      have hp : (referenceCheck ops after).2 = true ∧
          referencePackedGood (referenceCheck ops after).1 op = true := by
        simpa only [referenceCheck, Bool.and_eq_true] using hgood
      have hg : referenceGood (referenceCheck ops after).1.sem op :=
        (referencePackedGood_iff _ _).mp hp.2
      have hv' : FlowInvariant (Dual.pull (referenceCheck ops after).1.sem op.toDual) v := by
        simpa only [referenceCheck, Dual.PackedResponse.pull_sem] using hv
      have hs := reference_step_sound _ op hg (ms.headD false) v hv'
      exact ih hp.1 ms.tail (step [] (ms.headD false) v op.physical) hs

/-- Per-block certificate interface: the equation is kernel checked; this
    theorem supplies the semantic branch-stabilizer implication. -/
theorem referenceCheck_sound (ops : List (ReferenceOp (2^QD) (2^RD)))
    (before after : Dual.PackedResponse QD RD)
    (hc : referenceCheck ops after = (before, true))
    (ms : List Bool) (v : State (2^QD)) (hv : FlowInvariant before.sem v) :
    FlowInvariant after.sem (run [] (ops.map ReferenceOp.physical) ms v) := by
  apply referenceCheck_propagates ops after (by rw [hc]) ms v
  simpa only [hc] using hv

theorem referenceCheck_append (a b : List (ReferenceOp (2^QD) (2^RD)))
    (after : Dual.PackedResponse QD RD) :
    referenceCheck (a ++ b) after =
      let tail := referenceCheck b after
      let head := referenceCheck a tail.1
      (head.1, tail.2 && head.2) := by
  induction a with
  | nil => simp [referenceCheck]
  | cons op a ih =>
      simp only [List.cons_append, referenceCheck, ih]
      simp only [Bool.and_assoc]

theorem referenceCheck_join (a b : List (ReferenceOp (2^QD) (2^RD)))
    (before middle after : Dual.PackedResponse QD RD)
    (ha : referenceCheck a middle = (before,true))
    (hb : referenceCheck b after = (middle,true)) :
    referenceCheck (a ++ b) after = (before,true) := by
  rw [referenceCheck_append, hb]
  dsimp only
  rw [ha]
  rfl

@[simp] theorem readMask_zero (χ : BitReader) :
    readMask χ (fun _ : Fin Q => 0) = (fun _ => false) := by
  funext q; exact χ.map_zero

theorem final_invariant_initial (v : State Q) (hd : v.detectors = 0) (ho : v.observables = 0) :
    FlowInvariant (Dual.finalResponse Q R) v := by
  intro χ
  have hz : χ ((0,0) : Effect) = false := χ.map_zero
  simp [flowX, flowZ, Dual.finalResponse, classicalEffect, hd, ho, hz]

theorem final_invariant_fixed (v : State Q) (hv : FlowInvariant (Dual.finalResponse Q R) v)
    (χ : BitReader) :
    v.density = Register.scale (Register.sign (χ ((v.detectors,v.observables) : Effect))) v.density := by
  simpa [flowX, flowZ, Dual.finalResponse, classicalEffect] using hv χ

theorem density_neg_fixed_zero {A : Type} (ρ : A → A → ℂ)
    (h : ρ = Register.scale (-1) ρ) : ρ = 0 := by
  funext a b
  have hh := congrFun (congrFun h a) b
  change ρ a b = (-1 : ℂ) * ρ a b at hh
  have hz : (2 : ℂ) * ρ a b = 0 := by linear_combination hh
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem final_invariant_bit (v : State Q) (hv : FlowInvariant (Dual.finalResponse Q R) v)
    (hn : v.density ≠ 0) (χ : BitReader) :
    χ ((v.detectors,v.observables) : Effect) = false := by
  have hi := final_invariant_fixed v hv χ
  cases hb : χ ((v.detectors,v.observables) : Effect) with
  | false => rfl
  | true =>
      apply False.elim
      apply hn
      apply density_neg_fixed_zero
      simpa only [hb, Register.sign_true] using hi

/-- All ideal detector and logical parities vanish on every branch of nonzero
    algebraic Born weight. A false parity would force the entire matrix zero. -/
theorem final_invariant_outputs_zero (v : State Q)
    (hv : FlowInvariant (Dual.finalResponse Q R) v)
    (ht : Register.trace v.density ≠ 0) : v.detectors = 0 ∧ v.observables = 0 := by
  have hn : v.density ≠ 0 := by
    intro h
    apply ht
    simp [Register.trace, h]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    simpa [detectorBit] using final_invariant_bit v hv hn (detectorBit i)
  · apply Nat.eq_of_testBit_eq
    intro i
    simpa [observableBit] using final_invariant_bit v hv hn (observableBit i)

/-- End-to-end ideal reference certificate for a concrete source program.
    The initial density matrix and measurement branch are arbitrary. Only
    classical detector/logical accumulators must initially be zero. -/
theorem reference_ideal_outputs_zero (ops : List (ReferenceOp (2^QD) (2^RD)))
    (hc : referenceCheck ops (Dual.PackedResponse.final QD RD) =
      (Dual.PackedResponse.final QD RD, true))
    (ms : List Bool) (v : State (2^QD))
    (hd : v.detectors = 0) (ho : v.observables = 0)
    (ht : Register.trace (run [] (ops.map ReferenceOp.physical) ms v).density ≠ 0) :
    (run [] (ops.map ReferenceOp.physical) ms v).detectors = 0 ∧
      (run [] (ops.map ReferenceOp.physical) ms v).observables = 0 := by
  apply final_invariant_outputs_zero (R := 2^RD) _ _ ht
  have hv : FlowInvariant (Dual.PackedResponse.final QD RD).sem v := by
    rw [Dual.PackedResponse.final_sem]
    exact final_invariant_initial v hd ho
  have hs := referenceCheck_sound ops _ _ hc ms v hv
  simpa only [Dual.PackedResponse.final_sem] using hs

#print axioms referenceCheck_sound
#print axioms referenceCheck_join
#print axioms final_invariant_outputs_zero
#print axioms reference_ideal_outputs_zero
end
end PauliBridge.Coupling
