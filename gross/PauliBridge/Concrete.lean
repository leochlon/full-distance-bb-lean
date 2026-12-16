import LeanBB.Model

namespace PauliBridge.Concrete

/- Layer F only. Bit-packed executable relative Pauli frames. The source-to-IR
   binding and equivalence to the earlier homomorphism interpreter are separate
   obligations. Kernel evaluation below does not assert quantum adequacy. -/
structure Frame where
  x : Nat := 0
  z : Nat := 0
  record : Nat := 0
  detectors : Nat := 0
  observables : Nat := 0
  deriving DecidableEq, Repr

inductive Op where
  | cx (c t : Nat)
  | reset (q : Nat)
  | mz (q r : Nat)
  | mx (q r : Nat)
  | det (d : Nat) (rs : List Nat)
  | obs (o : Nat) (rs : List Nat)
  | noise (loc kind q t : Nat)
  | tick
  deriving DecidableEq, Repr

structure Fault where
  location : Nat
  pauli : Nat
  deriving DecidableEq, Repr

def flip (v q : Nat) (b : Bool) : Nat :=
  if b then v ^^^ (1 <<< q) else v

def clear (v q : Nat) : Nat := flip v q (v.testBit q)

def parity (r : Nat) (rs : List Nat) : Bool :=
  rs.foldl (fun b i => Bool.xor b (r.testBit i)) false

def choice (fs : List Fault) (loc : Nat) : Nat :=
  match fs.find? (fun f => f.location == loc) with
  | none => 0
  | some f => f.pauli

def inject (s : Frame) (q t p : Nat) (two : Bool) : Frame :=
  let x := flip s.x q (p.testBit 0)
  let z := flip s.z q (p.testBit 1)
  { s with
    x := if two then flip x t (p.testBit 2) else x
    z := if two then flip z t (p.testBit 3) else z }

def step (fs : List Fault) (s : Frame) : Op → Frame
  | .cx c t => { s with
      x := flip s.x t (s.x.testBit c)
      z := flip s.z c (s.z.testBit t) }
  | .reset q => { s with x := clear s.x q, z := clear s.z q }
  | .mz q r => { s with record := flip (clear s.record r) r (s.x.testBit q) }
  | .mx q r => { s with record := flip (clear s.record r) r (s.z.testBit q) }
  | .det d rs => { s with detectors := flip s.detectors d (parity s.record rs) }
  | .obs o rs => { s with observables := flip s.observables o (parity s.record rs) }
  | .noise loc kind q t => inject s q t (choice fs loc) (kind == 3)
  | .tick => s

def run (fs : List Fault) (ops : List Op) (s : Frame) : Frame :=
  ops.foldl (step fs) s

theorem run_append (fs : List Fault) (a b : List Op) (s : Frame) :
    run fs (a ++ b) s = run fs b (run fs a s) := by
  simp [run, List.foldl_append]

/- Noise kinds: 0=X_ERROR, 1=Z_ERROR, 2=DEPOLARIZE1, 3=DEPOLARIZE2.
   The nonidentity two-qubit alternatives are precisely codes 1,...,15.
   Every Fault is ONE location event regardless of the code's support. -/
def allowed (kind p : Nat) : Bool :=
  match kind with
  | 0 => p == 1
  | 1 => p == 2
  | 2 => 0 < p && p < 4
  | 3 => 0 < p && p < 16
  | _ => false

def supported (ops : List Op) (f : Fault) : Bool := ops.any fun op =>
  match op with
  | .noise loc kind _ _ => loc == f.location && allowed kind f.pauli
  | _ => false

def valid (ops : List Op) (fs : List Fault) : Prop :=
  (fs.map Fault.location).Nodup ∧ ∀ f ∈ fs, supported ops f = true

instance (ops : List Op) (fs : List Fault) : Decidable (valid ops fs) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem two_qubit_alternatives :
    (List.range 16).filter (allowed 3) = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  decide

#print axioms run_append
#print axioms two_qubit_alternatives
end PauliBridge.Concrete
