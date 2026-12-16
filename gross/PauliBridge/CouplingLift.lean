import PauliBridge.CouplingCircuit
import PauliBridge.SourceBounds

namespace PauliBridge.Coupling

/-- A checked source operation determines an operation on the named finite
    register. Its erasure is exactly the original atomic source operation. -/
def liftOp {n : Nat} (op : Source.Op) (h : op.wireValid n = true) : Op n := by
  cases op with
  | cx c t =>
      have hs : (c < n ∧ t < n) ∧ c ≠ t := by simpa [Source.Op.wireValid] using h
      exact .cx ⟨c, hs.1.1⟩ ⟨t, hs.1.2⟩ (fun e => hs.2 (congrArg Fin.val e))
  | resetZ q =>
      exact .resetZ ⟨q, by simpa [Source.Op.wireValid] using h⟩
  | resetX q =>
      exact .resetX ⟨q, by simpa [Source.Op.wireValid] using h⟩
  | mz q r =>
      exact .mz ⟨q, by simpa [Source.Op.wireValid] using h⟩ r
  | mx q r =>
      exact .mx ⟨q, by simpa [Source.Op.wireValid] using h⟩ r
  | det d rs => exact .det d rs
  | obs o rs => exact .obs o rs
  | noise loc kind q t =>
      have hs : q < n ∧ t < n := by
        simp only [Source.Op.wireValid, Bool.and_eq_true] at h
        exact ⟨of_decide_eq_true h.1.1.1, of_decide_eq_true h.1.1.2⟩
      exact .noise loc kind ⟨q, hs.1⟩ ⟨t, hs.2⟩
  | tick => exact .tick

@[simp] theorem liftOp_erase {n : Nat} (op : Source.Op) (h : op.wireValid n = true) :
    (liftOp op h).erase = op := by
  cases op <;> rfl

def liftProgram {n : Nat} : (ops : List Source.Op) →
    (ops.all (Source.Op.wireValid n) = true) → List (Op n)
  | [], _ => []
  | op :: ops, h => by
      have hh : op.wireValid n = true ∧ ops.all (Source.Op.wireValid n) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using h
      exact liftOp op hh.1 :: liftProgram ops hh.2

@[simp] theorem liftProgram_erase {n : Nat} (ops : List Source.Op)
    (h : ops.all (Source.Op.wireValid n) = true) :
    (liftProgram ops h).map Op.erase = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      simp only [liftProgram, List.map_cons, liftOp_erase, ih]

/-- The quantum interpreter and the certified packed interpreter execute
    exactly the same atomic program, with reset basis preserved on the
    quantum side and deliberately erased on the packed-frame side. -/
theorem liftProgram_frameOps {n : Nat} (ops : List Source.Op)
    (h : ops.all (Source.Op.wireValid n) = true) :
    (liftProgram ops h).map Op.frameOp = ops.map Source.Op.erase := by
  change (liftProgram ops h).map (Source.Op.erase ∘ Op.erase) = _
  rw [← List.map_map, liftProgram_erase]

#print axioms liftOp_erase
#print axioms liftProgram_erase
#print axioms liftProgram_frameOps
end PauliBridge.Coupling
