import PauliBridge.DualCore

namespace PauliBridge.Dual
open LeanBB

structure Response (Q R : Nat) where
  x : Fin Q → Effect
  z : Fin Q → Effect
  record : Fin R → Effect

def output (s : Concrete.Frame) : Effect := (s.detectors, s.observables)

def detBasis (d : Nat) : Effect := ((1 <<< d : Nat), 0)
def obsBasis (o : Nat) : Effect := (0, (1 <<< o : Nat))

def evaluate (w : Response Q R) (s : Concrete.Frame) : Effect :=
  output s + dot w.x s.x + dot w.z s.z + dot w.record s.record

def finalResponse (Q R : Nat) : Response Q R :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

@[simp] theorem evaluate_final (Q R : Nat) (s : Concrete.Frame) :
    evaluate (finalResponse Q R) s = output s := by
  simp [evaluate, finalResponse]

@[simp] theorem evaluate_zero (w : Response Q R) :
    evaluate w Concrete.Linear.zero = 0 := by
  simp [evaluate, Concrete.Linear.zero, output]

def pullCX (w : Response Q R) (c t : Fin Q) : Response Q R :=
  ⟨addAt w.x c (w.x t), addAt w.z t (w.z c), w.record⟩

theorem dual_cx (w : Response Q R) (c t : Fin Q) (fs : List Concrete.Fault)
    (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s (.cx c.val t.val)) = evaluate (pullCX w c t) s := by
  simp only [evaluate, Concrete.step, pullCX, dot_flip, dot_addAt, output] <;> abel

def pullReset (w : Response Q R) (q : Fin Q) : Response Q R :=
  ⟨addAt w.x q (w.x q), addAt w.z q (w.z q), w.record⟩

theorem dual_reset (w : Response Q R) (q : Fin Q) (fs : List Concrete.Fault)
    (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s (.reset q.val)) = evaluate (pullReset w q) s := by
  simp only [evaluate, Concrete.step, pullReset, dot_clear, dot_addAt, output]

def pullMZ (w : Response Q R) (q : Fin Q) (r : Fin R) : Response Q R :=
  ⟨addAt w.x q (w.record r), w.z, addAt w.record r (w.record r)⟩

theorem dual_mz (w : Response Q R) (q : Fin Q) (r : Fin R)
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s (.mz q.val r.val)) = evaluate (pullMZ w q r) s := by
  simp only [evaluate, Concrete.step, pullMZ, dot_flip, dot_clear, dot_addAt, output] <;> abel

def pullMX (w : Response Q R) (q : Fin Q) (r : Fin R) : Response Q R :=
  ⟨w.x, addAt w.z q (w.record r), addAt w.record r (w.record r)⟩

theorem dual_mx (w : Response Q R) (q : Fin Q) (r : Fin R)
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s (.mx q.val r.val)) = evaluate (pullMX w q r) s := by
  simp only [evaluate, Concrete.step, pullMX, dot_flip, dot_clear, dot_addAt, output] <;> abel

theorem parity_fold_start (v : Nat) (rs : List Nat) (b : Bool) :
    rs.foldl (fun a i => Bool.xor a (v.testBit i)) b =
      Bool.xor b (Concrete.parity v rs) := by
  induction rs generalizing b with
  | nil => simp [Concrete.parity]
  | cons r rs ih =>
      change rs.foldl (fun a i => Bool.xor a (v.testBit i)) (Bool.xor b (v.testBit r)) =
        Bool.xor b (rs.foldl (fun a i => Bool.xor a (v.testBit i)) (Bool.xor false (v.testBit r)))
      rw [ih, ih]
      simp [Bool.xor_assoc]

theorem parity_cons (v r : Nat) (rs : List Nat) :
    Concrete.parity v (r :: rs) = Bool.xor (v.testBit r) (Concrete.parity v rs) := by
  change rs.foldl (fun a i => Bool.xor a (v.testBit i)) (Bool.xor false (v.testBit r)) = _
  simpa using parity_fold_start v rs (v.testBit r)

def addMany (w : Fin n → Effect) (rs : List (Fin n)) (e : Effect) : Fin n → Effect :=
  rs.foldl (fun u r => addAt u r e) w

theorem dot_addMany (w : Fin n → Effect) (rs : List (Fin n)) (e : Effect) (v : Nat) :
    dot (addMany w rs e) v =
      dot w v + select (Concrete.parity v (rs.map Fin.val)) e := by
  induction rs generalizing w with
  | nil => simp [addMany, Concrete.parity]
  | cons r rs ih =>
      change dot (addMany (addAt w r e) rs e) v =
        dot w v + select (Concrete.parity v (r.val :: rs.map Fin.val)) e
      rw [ih, dot_addAt, parity_cons, select_xor]
      abel

def pullRecords (w : Response Q R) (rs : List (Fin R)) (e : Effect) : Response Q R :=
  { w with record := addMany w.record rs e }

theorem output_det (s : Concrete.Frame) (d : Nat) (b : Bool) :
    output { s with detectors := Concrete.flip s.detectors d b } =
      output s + select b (detBasis d) := by
  cases b <;> apply Prod.ext <;>
    simp [output, Concrete.flip, select, detBasis] <;> rfl

theorem output_obs (s : Concrete.Frame) (o : Nat) (b : Bool) :
    output { s with observables := Concrete.flip s.observables o b } =
      output s + select b (obsBasis o) := by
  cases b <;> apply Prod.ext <;>
    simp [output, Concrete.flip, select, obsBasis] <;> rfl

theorem dual_det (w : Response Q R) (d : Nat) (rs : List (Fin R))
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s (.det d (rs.map Fin.val))) =
      evaluate (pullRecords w rs (detBasis d)) s := by
  simp only [evaluate, Concrete.step, pullRecords, dot_addMany, output_det]
  abel

theorem dual_obs (w : Response Q R) (o : Nat) (rs : List (Fin R))
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s (.obs o (rs.map Fin.val))) =
      evaluate (pullRecords w rs (obsBasis o)) s := by
  simp only [evaluate, Concrete.step, pullRecords, dot_addMany, output_obs]
  abel

def wordEffect (w : Response Q R) (q t : Fin Q) (p : Nat) (two : Bool) : Effect :=
  select (p.testBit 0) (w.x q) + select (p.testBit 1) (w.z q) +
    if two then select (p.testBit 2) (w.x t) + select (p.testBit 3) (w.z t) else 0

theorem dual_inject (w : Response Q R) (q t : Fin Q) (p : Nat) (two : Bool)
    (s : Concrete.Frame) :
    evaluate w (Concrete.inject s q.val t.val p two) =
      evaluate w s + wordEffect w q t p two := by
  cases two <;>
    simp only [evaluate, Concrete.inject, wordEffect, Bool.false_eq_true, Bool.true_eq,
      if_false, if_true, dot_flip, add_zero, output] <;> abel

#print axioms dual_cx
#print axioms dual_reset
#print axioms dual_mz
#print axioms dual_mx
#print axioms dual_det
#print axioms dual_obs
#print axioms dual_inject
end PauliBridge.Dual
