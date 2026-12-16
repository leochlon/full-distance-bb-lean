import PauliBridge.CouplingLift
import PauliBridge.FastBackward

namespace PauliBridge.Coupling
local instance : DecidableEq LeanBB.XorNat := inferInstanceAs (DecidableEq Nat)

/-- Reference-flow syntax: physical reset basis and all finite table bounds
    are explicit. Q may include unused spectator wires. -/
inductive ReferenceOp (Q R : Nat) where
  | cx (c t : Fin Q) (distinct : c ≠ t)
  | resetZ (q : Fin Q)
  | resetX (q : Fin Q)
  | mz (q : Fin Q) (r : Fin R)
  | mx (q : Fin Q) (r : Fin R)
  | det (d : Nat) (rs : List (Fin R))
  | obs (o : Nat) (rs : List (Fin R))
  | noise (loc kind : Nat) (q t : Fin Q)
  | tick

def ReferenceOp.physical : ReferenceOp Q R → Op Q
  | .cx c t h => .cx c t h
  | .resetZ q => .resetZ q
  | .resetX q => .resetX q
  | .mz q r => .mz q r.val
  | .mx q r => .mx q r.val
  | .det d rs => .det d (rs.map Fin.val)
  | .obs o rs => .obs o (rs.map Fin.val)
  | .noise loc kind q t => .noise loc kind q t
  | .tick => .tick

def ReferenceOp.toDual : ReferenceOp Q R → Dual.BoundedOp Q R
  | .cx c t _ => .cx c t
  | .resetZ q | .resetX q => .reset q
  | .mz q r => .mz q r
  | .mx q r => .mx q r
  | .det d rs => .det d rs
  | .obs o rs => .obs o rs
  | .noise loc kind q t => .noise loc kind q t
  | .tick => .tick

@[simp] theorem ReferenceOp.frameOp (op : ReferenceOp Q R) :
    op.physical.frameOp = op.toDual.erase := by cases op <;> rfl

/-- An observable flow may not anticommute with a projective measurement or
    with the state prepared by a reset. All other steps are unconstrained. -/
def referenceGood (w : Dual.Response Q R) : ReferenceOp Q R → Prop
  | .resetZ q | .mz q _ => w.z q = 0
  | .resetX q | .mx q _ => w.x q = 0
  | _ => True

def referencePackedGood (w : Dual.PackedResponse QD RD) : ReferenceOp (2^QD) (2^RD) → Bool
  | .resetZ q | .mz q _ => decide (w.z.get q.val = 0)
  | .resetX q | .mx q _ => decide (w.x.get q.val = 0)
  | _ => true

theorem referencePackedGood_iff (w : Dual.PackedResponse QD RD)
    (op : ReferenceOp (2^QD) (2^RD)) :
    referencePackedGood w op = true ↔ referenceGood w.sem op := by
  cases op <;> simp [referencePackedGood, referenceGood, Dual.PackedResponse.sem, Dual.Table.function]

/-- Concrete certificate checker. Its before/after response states can be the
    exact same tables used by the exhaustive Pauli export checker. -/
def referenceCheck : List (ReferenceOp (2^QD) (2^RD)) → Dual.PackedResponse QD RD →
    Dual.PackedResponse QD RD × Bool
  | [], w => (w, true)
  | op :: ops, w =>
      let rest := referenceCheck ops w
      (rest.1.pull op.toDual, rest.2 && referencePackedGood rest.1 op)

#print axioms ReferenceOp.frameOp
#print axioms referencePackedGood_iff
end PauliBridge.Coupling
