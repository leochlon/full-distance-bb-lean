import PauliBridge.DualStep

namespace PauliBridge.Dual
open LeanBB

/-- Bounds are carried by the syntax. Erasure returns the original executable
    operations, with all raw record and output indices preserved. -/
inductive BoundedOp (Q R : Nat) where
  | cx (c t : Fin Q)
  | reset (q : Fin Q)
  | mz (q : Fin Q) (r : Fin R)
  | mx (q : Fin Q) (r : Fin R)
  | det (d : Nat) (rs : List (Fin R))
  | obs (o : Nat) (rs : List (Fin R))
  | noise (loc kind : Nat) (q t : Fin Q)
  | tick

def BoundedOp.erase : BoundedOp Q R → Concrete.Op
  | .cx c t => .cx c.val t.val
  | .reset q => .reset q.val
  | .mz q r => .mz q.val r.val
  | .mx q r => .mx q.val r.val
  | .det d rs => .det d (rs.map Fin.val)
  | .obs o rs => .obs o (rs.map Fin.val)
  | .noise loc kind q t => .noise loc kind q.val t.val
  | .tick => .tick

def pull (w : Response Q R) : BoundedOp Q R → Response Q R
  | .cx c t => pullCX w c t
  | .reset q => pullReset w q
  | .mz q r => pullMZ w q r
  | .mx q r => pullMX w q r
  | .det d rs => pullRecords w rs (detBasis d)
  | .obs o rs => pullRecords w rs (obsBasis o)
  | .noise _ _ _ _ => w
  | .tick => w

structure LocalResponse where
  location : Nat
  kind : Nat
  xq : Effect
  zq : Effect
  xt : Effect
  zt : Effect

def LocalResponse.apply (r : LocalResponse) (p : Nat) : Effect :=
  select (p.testBit 0) r.xq + select (p.testBit 1) r.zq +
    if r.kind == 3 then select (p.testBit 2) r.xt + select (p.testBit 3) r.zt else 0

def atNoise (w : Response Q R) (loc kind : Nat) (q t : Fin Q) : LocalResponse :=
  ⟨loc, kind, w.x q, w.z q, w.x t, w.z t⟩

def contribution (w : Response Q R) (op : BoundedOp Q R)
    (fs : List Concrete.Fault) : Effect :=
  match op with
  | .noise loc kind q t => (atNoise w loc kind q t).apply (Concrete.choice fs loc)
  | _ => 0

theorem step_dual (w : Response Q R) (op : BoundedOp Q R)
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate w (Concrete.step fs s op.erase) =
      evaluate (pull w op) s + contribution w op fs := by
  cases op with
  | cx c t => simpa only [BoundedOp.erase, pull, contribution, add_zero] using dual_cx w c t fs s
  | reset q => simpa only [BoundedOp.erase, pull, contribution, add_zero] using dual_reset w q fs s
  | mz q r => simpa only [BoundedOp.erase, pull, contribution, add_zero] using dual_mz w q r fs s
  | mx q r => simpa only [BoundedOp.erase, pull, contribution, add_zero] using dual_mx w q r fs s
  | det d rs => simpa only [BoundedOp.erase, pull, contribution, add_zero] using dual_det w d rs fs s
  | obs o rs => simpa only [BoundedOp.erase, pull, contribution, add_zero] using dual_obs w o rs fs s
  | noise loc kind q t =>
      exact dual_inject w q t (Concrete.choice fs loc) (kind == 3) s
  | tick => simp only [BoundedOp.erase, Concrete.step, pull, contribution, add_zero]

def prependResponse (w : Response Q R) (op : BoundedOp Q R)
    (rs : List LocalResponse) : List LocalResponse :=
  match op with
  | .noise loc kind q t => atNoise w loc kind q t :: rs
  | _ => rs

def contributions (rs : List LocalResponse) (fs : List Concrete.Fault) : Effect :=
  (rs.map (fun r => r.apply (Concrete.choice fs r.location))).sum

theorem contributions_prepend (w : Response Q R) (op : BoundedOp Q R)
    (rs : List LocalResponse) (fs : List Concrete.Fault) :
    contributions (prependResponse w op rs) fs =
      contribution w op fs + contributions rs fs := by
  cases op <;> simp [prependResponse, contributions, contribution, atNoise]

/-- One reverse traversal computes the four response coefficients at every
    physical location. Its mathematical specification is independent of a
    particular lookup-table representation. -/
def backward : List (BoundedOp Q R) → Response Q R → Response Q R × List LocalResponse
  | [], w => (w, [])
  | op :: ops, w =>
      let rest := backward ops w
      (pull rest.1 op, prependResponse rest.1 op rest.2)

theorem backward_correct (ops : List (BoundedOp Q R)) (w : Response Q R)
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate w (Concrete.run fs (ops.map BoundedOp.erase) s) =
      evaluate (backward ops w).1 s + contributions (backward ops w).2 fs := by
  induction ops generalizing s with
  | nil => simp [Concrete.run, backward, contributions]
  | cons op ops ih =>
      change evaluate w (Concrete.run fs (ops.map BoundedOp.erase)
        (Concrete.step fs s op.erase)) = _
      rw [ih, step_dual]
      simp only [backward, contributions_prepend]
      exact add_assoc _ _ _

/-- The full packed interpreter's exact detector/logical output equals the
    sum of entries from a single backwards response table. No assumed
    forward/backward correspondence and no quantum adequacy premise is used. -/
theorem readout_from_backward (ops : List (BoundedOp Q R)) (fs : List Concrete.Fault) :
    output (Concrete.run fs (ops.map BoundedOp.erase) Concrete.Linear.zero) =
      contributions (backward ops (finalResponse Q R)).2 fs := by
  have h := backward_correct ops (finalResponse Q R) fs Concrete.Linear.zero
  simpa only [evaluate_final, evaluate_zero, zero_add] using h

#print axioms step_dual
#print axioms backward_correct
#print axioms readout_from_backward

end PauliBridge.Dual
