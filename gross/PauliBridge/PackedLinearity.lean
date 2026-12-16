import PauliBridge.Concrete

namespace PauliBridge.Concrete.Linear

theorem bool_xor_shuffle (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
      Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

@[simp] theorem flip_bit (v q : Nat) (b : Bool) (i : Nat) :
    (flip v q b).testBit i = if i = q then Bool.xor (v.testBit i) b else v.testBit i := by
  cases b with
  | false => simp [flip]
  | true =>
      simp only [flip, if_true, Nat.testBit_xor,
        Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : i = q
      · subst i; simp
      · have h' : q ≠ i := Ne.symm h
        simp [h, h']

@[simp] theorem clear_bit (v q i : Nat) :
    (clear v q).testBit i = if i = q then false else v.testBit i := by
  by_cases h : i = q <;> simp [clear, flip_bit, h]

theorem flip_xor (a b q : Nat) (x y : Bool) :
    flip (a ^^^ b) q (Bool.xor x y) = flip a q x ^^^ flip b q y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [flip_bit, Nat.testBit_xor]
  by_cases h : i = q
  · simp only [if_pos h]
    exact bool_xor_shuffle _ _ _ _
  · simp only [if_neg h]

theorem clear_xor (a b q : Nat) :
    clear (a ^^^ b) q = clear a q ^^^ clear b q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i = q <;> simp [clear_bit, h]

theorem parity_fold_xor (a b : Nat) (rs : List Nat) (x y : Bool) :
    rs.foldl (fun s i => Bool.xor s ((a ^^^ b).testBit i)) (Bool.xor x y) =
      Bool.xor (rs.foldl (fun s i => Bool.xor s (a.testBit i)) x)
        (rs.foldl (fun s i => Bool.xor s (b.testBit i)) y) := by
  induction rs generalizing x y with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.foldl_cons, Nat.testBit_xor]
      rw [bool_xor_shuffle]
      simpa only [Nat.testBit_xor] using
        ih (Bool.xor x (a.testBit r)) (Bool.xor y (b.testBit r))

theorem parity_xor (a b : Nat) (rs : List Nat) :
    parity (a ^^^ b) rs = Bool.xor (parity a rs) (parity b rs) :=
  parity_fold_xor a b rs false false

theorem parity_fold_zero (rs : List Nat) (b : Bool) :
    rs.foldl (fun s i => Bool.xor s ((0 : Nat).testBit i)) b = b := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [List.foldl_cons, Nat.zero_testBit, Bool.xor_false] using ih

@[simp] theorem parity_zero (rs : List Nat) : parity 0 rs = false :=
  parity_fold_zero rs false

def zero : Frame := ⟨0, 0, 0, 0, 0⟩

def plus (a b : Frame) : Frame :=
  ⟨a.x ^^^ b.x, a.z ^^^ b.z, a.record ^^^ b.record,
   a.detectors ^^^ b.detectors, a.observables ^^^ b.observables⟩

@[simp] theorem zero_plus (a : Frame) : plus zero a = a := by
  cases a
  simp [plus, zero]

@[simp] theorem plus_zero (a : Frame) : plus a zero = a := by
  cases a
  simp [plus, zero]

theorem inject_plus (a b : Frame) (q t p r : Nat) (two : Bool) :
    inject (plus a b) q t (p ^^^ r) two =
      plus (inject a q t p two) (inject b q t r two) := by
  cases two <;> simp only [inject, plus, Nat.testBit_xor, flip_xor] <;> rfl

/-- The executable step is linear in the incoming frame and in the whole
    Pauli word selected at each noise location. This theorem does not assume
    a correspondence to a separate interpreter. -/
theorem step_plus (fs gs hs : List Fault)
    (hc : ∀ loc, choice hs loc = choice fs loc ^^^ choice gs loc)
    (a b : Frame) (op : Op) :
    step hs (plus a b) op = plus (step fs a op) (step gs b op) := by
  cases op with
  | cx c t => simp only [step, plus, Nat.testBit_xor, flip_xor]
  | reset q => simp only [step, plus, clear_xor]
  | mz q r => simp only [step, plus, clear_xor, Nat.testBit_xor, flip_xor]
  | mx q r => simp only [step, plus, clear_xor, Nat.testBit_xor, flip_xor]
  | det d rs => simp only [step, plus, parity_xor, flip_xor]
  | obs o rs => simp only [step, plus, parity_xor, flip_xor]
  | noise loc kind q t =>
      simpa only [step, hc] using
        inject_plus a b q t (choice fs loc) (choice gs loc) (kind == 3)
  | tick => rfl

theorem run_plus (fs gs hs : List Fault)
    (hc : ∀ loc, choice hs loc = choice fs loc ^^^ choice gs loc)
    (ops : List Op) (a b : Frame) :
    run hs ops (plus a b) = plus (run fs ops a) (run gs ops b) := by
  induction ops generalizing a b with
  | nil => rfl
  | cons op ops ih =>
      change run hs ops (step hs (plus a b) op) =
        plus (run fs ops (step fs a op)) (run gs ops (step gs b op))
      rw [step_plus fs gs hs hc]
      exact ih _ _

@[simp] theorem step_empty_zero (op : Op) : step [] zero op = zero := by
  cases op <;> simp [step, zero, choice, inject, flip, clear, parity_zero]

@[simp] theorem run_empty_zero (ops : List Op) : run [] ops zero = zero := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      change run [] ops (step [] zero op) = zero
      rw [step_empty_zero]
      exact ih

#print axioms run_plus
#print axioms run_empty_zero

end PauliBridge.Concrete.Linear
