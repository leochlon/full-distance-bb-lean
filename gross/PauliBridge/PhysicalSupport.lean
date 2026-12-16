import PauliBridge.CouplingCircuit

namespace PauliBridge.PhysicalSupport
noncomputable section
open Register

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Reindex the complete trace into one physical wire and all spectators. -/
theorem trace_unfocus (q : Q) (ρ : Quantum.Density (Bits (Rest q))) :
    trace (unfocus q ρ) =
      ∑ e : Bits (Rest q), (ρ (false, e) (false, e) + ρ (true, e) (true, e)) := by
  classical
  change (∑ a : Bits Q, ρ (splitEquiv q a) (splitEquiv q a)) = _
  rw [(splitEquiv q).sum_comp (fun a => ρ a a), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  ac_rfl

theorem trace_focus (q : Q) (ρ : Density Q) :
    trace ρ = ∑ e : Bits (Rest q),
      (focus q ρ (false, e) (false, e) + focus q ρ (true, e) (true, e)) := by
  simpa only [unfocus_focus] using trace_unfocus q (focus q ρ)

theorem trace_cnot (c t : Q) (h : c ≠ t) (ρ : Density Q) :
    trace (cnot c t ρ) = trace ρ := by
  let e : Bits Q ≃ Bits Q :=
    ⟨cnotBits c t, cnotBits c t, cnotBits_involutive c t h, cnotBits_involutive c t h⟩
  change (∑ a : Bits Q, ρ (e a) (e a)) = ∑ a : Bits Q, ρ a a
  exact e.sum_comp (fun a => ρ a a)

theorem trace_resetZ (q : Q) (ρ : Density Q) : trace (resetZ q ρ) = trace ρ := by
  rw [resetZ, trace_unfocus, trace_focus q ρ]
  apply Finset.sum_congr rfl
  intro e he
  simp [Quantum.resetZ]

theorem trace_resetX (q : Q) (ρ : Density Q) : trace (resetX q ρ) = trace ρ := by
  rw [resetX, trace_unfocus, trace_focus q ρ]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Quantum.resetX]
  ring

/-- Summing both unnormalized measurement outcomes preserves total weight. -/
theorem trace_projectZ_sum (q : Q) (ρ : Density Q) :
    trace (projectZ q false ρ) + trace (projectZ q true ρ) = trace ρ := by
  simp only [projectZ, trace_unfocus]
  rw [← Finset.sum_add_distrib, trace_focus q ρ]
  apply Finset.sum_congr rfl
  intro e he
  simp [Quantum.projectZ]

theorem trace_projectX_sum (q : Q) (ρ : Density Q) :
    trace (projectX q false ρ) + trace (projectX q true ρ) = trace ρ := by
  simp only [projectX, trace_unfocus]
  rw [← Finset.sum_add_distrib, trace_focus q ρ]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Quantum.projectX, Quantum.signX, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  ring

theorem nonzero_summand {a b t : ℂ} (hs : a + b = t) (ht : t ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra h
  push_neg at h
  apply ht
  rw [← hs, h.1, h.2, add_zero]

/-- Every actual gate/channel has at least one branch of nonzero weight when
    its input has nonzero trace. Resets are trace-and-prepare channels. -/
theorem nonzero_step {n : Nat} (fs : List Concrete.Fault) (op : Coupling.Op n)
    (v : Coupling.State n) (hv : trace v.density ≠ 0) :
    ∃ m : Bool, trace (Coupling.step fs m v op).density ≠ 0 := by
  cases op with
  | cx c t h =>
      refine ⟨false, ?_⟩
      simpa only [Coupling.step, trace_cnot c t h] using hv
  | resetZ q =>
      refine ⟨false, ?_⟩
      simpa only [Coupling.step, trace_resetZ] using hv
  | resetX q =>
      refine ⟨false, ?_⟩
      simpa only [Coupling.step, trace_resetX] using hv
  | mz q r =>
      rcases nonzero_summand (trace_projectZ_sum q v.density) hv with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  | mx q r =>
      rcases nonzero_summand (trace_projectX_sum q v.density) hv with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  | det d rs => exact ⟨false, hv⟩
  | obs o rs => exact ⟨false, hv⟩
  | noise loc kind q t =>
      refine ⟨false, ?_⟩
      simpa only [Coupling.step, Coupling.conjugate, trace_pauli] using hv
  | tick => exact ⟨false, hv⟩

/-- Non-vacuity of branch support is proved gate by gate, without enumerating
    exponentially many measurement strings or assuming a supported branch. -/
theorem nonzero_branch {n : Nat} (fs : List Concrete.Fault)
    (ops : List (Coupling.Op n)) (v : Coupling.State n) (hv : trace v.density ≠ 0) :
    ∃ ms : List Bool, ms.length = ops.length ∧
      trace (Coupling.run fs ops ms v).density ≠ 0 := by
  induction ops generalizing v with
  | nil => exact ⟨[], rfl, hv⟩
  | cons op ops ih =>
      obtain ⟨m, hm⟩ := nonzero_step fs op v hv
      obtain ⟨ms, hlen, hout⟩ := ih (Coupling.step fs m v op) hm
      refine ⟨m :: ms, ?_, hout⟩
      simp only [List.length_cons, hlen]

/-- A concrete normalized rank-one input: the all-zero computational state. -/
def zeroDensity (n : Nat) : Coupling.Density n := fun a b =>
  if a = (fun _ => false) ∧ b = (fun _ => false) then 1 else 0

theorem trace_zeroDensity (n : Nat) : trace (zeroDensity n) = 1 := by
  classical
  simp [trace, zeroDensity]

def zeroState (n : Nat) : Coupling.State n := ⟨zeroDensity n, 0, 0, 0⟩

theorem zeroState_nonzero (n : Nat) : trace (zeroState n).density ≠ 0 := by
  rw [zeroState, trace_zeroDensity]
  exact one_ne_zero

#print axioms trace_projectZ_sum
#print axioms trace_projectX_sum
#print axioms nonzero_branch
#print axioms trace_zeroDensity
end
end PauliBridge.PhysicalSupport
