import PauliBridge.PackedLinearity

namespace PauliBridge.Concrete.Linear

@[simp] theorem choice_nil (loc : Nat) : choice [] loc = 0 := rfl

theorem choice_cons (f : Fault) (fs : List Fault) (loc : Nat) :
    choice (f :: fs) loc =
      if f.location = loc then f.pauli else choice fs loc := by
  by_cases h : f.location = loc <;> simp [choice, List.find?_cons, h]

theorem choice_not_mem (fs : List Fault) (loc : Nat)
    (h : loc ∉ fs.map Fault.location) : choice fs loc = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hn : f.location ≠ loc := by
        intro he
        exact h (by simp [he])
      have ht : loc ∉ fs.map Fault.location := by
        intro hm
        exact h (by simp [hm])
      rw [choice_cons, if_neg hn]
      exact ih ht

theorem choice_cons_xor (f : Fault) (fs : List Fault)
    (hf : f.location ∉ fs.map Fault.location) (loc : Nat) :
    choice (f :: fs) loc = choice [f] loc ^^^ choice fs loc := by
  rw [choice_cons, choice_cons, choice_nil]
  by_cases h : f.location = loc
  · have hz : choice fs loc = 0 := choice_not_mem fs loc (h ▸ hf)
    simp [h, hz]
  · simp [h]

theorem run_cons (ops : List Op) (f : Fault) (fs : List Fault)
    (hf : f.location ∉ fs.map Fault.location) :
    run (f :: fs) ops zero = plus (run [f] ops zero) (run fs ops zero) := by
  simpa only [zero_plus] using
    run_plus [f] fs (f :: fs) (choice_cons_xor f fs hf) ops zero zero

def sumFrames : List Frame → Frame
  | [] => zero
  | a :: xs => plus a (sumFrames xs)

/-- For every list of distinct physical locations, the actual executable
    interpreter's full frame equals the XOR of its singleton-fault runs.
    Each fault remains a whole one- or two-qubit Pauli word. No abstract
    interpreter refinement or assumed composition premise is used. -/
theorem run_multi (ops : List Op) (fs : List Fault)
    (hf : (fs.map Fault.location).Nodup) :
    run fs ops zero = sumFrames (fs.map (fun f => run [f] ops zero)) := by
  induction fs with
  | nil => exact run_empty_zero ops
  | cons f fs ih =>
      have hh : f.location ∉ fs.map Fault.location ∧ (fs.map Fault.location).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using hf
      rw [run_cons ops f fs hh.1, ih hh.2]
      rfl

theorem valid_run_multi (ops : List Op) (fs : List Fault) (hv : valid ops fs) :
    run fs ops zero = sumFrames (fs.map (fun f => run [f] ops zero)) :=
  run_multi ops fs hv.1

def readout (s : Frame) : Nat × Nat := (s.detectors, s.observables)

def xorPair (a b : Nat × Nat) : Nat × Nat :=
  (a.1 ^^^ b.1, a.2 ^^^ b.2)

def sumEffects : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | a :: xs => xorPair a (sumEffects xs)

theorem readout_sumFrames (xs : List Frame) :
    readout (sumFrames xs) = sumEffects (xs.map readout) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change xorPair (readout a) (readout (sumFrames xs)) =
        xorPair (readout a) (sumEffects (xs.map readout))
      rw [ih]

theorem valid_effect_composition (ops : List Op) (fs : List Fault) (hv : valid ops fs) :
    readout (run fs ops zero) =
      sumEffects (fs.map (fun f => readout (run [f] ops zero))) := by
  rw [valid_run_multi ops fs hv, readout_sumFrames]
  simp only [List.map_map, Function.comp_def]

#print axioms run_multi
#print axioms valid_run_multi
#print axioms valid_effect_composition

end PauliBridge.Concrete.Linear
