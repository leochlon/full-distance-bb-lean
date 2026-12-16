import PauliBridge.SourceAST
import PauliBridge.SourceBounds

/-! An ASCII renderer whose result is a list of byte values. It avoids kernel
reduction of repeated String/ByteArray append. Each concrete output byte is
checked against an embedded natural-number literal. The external manifest
compares those literal byte lists directly with the frozen files.
-/
namespace PauliBridge.Source

abbrev Bytes := List Nat

def decimalDigitsAux : Nat → Nat → Bytes → Bytes
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      if n < 10 then (48 + n) :: acc
      else decimalDigitsAux fuel (n / 10) ((48 + n % 10) :: acc)

def natBytes (n : Nat) : Bytes := decimalDigitsAux (n + 1) n []

def Decimal.bytes (p : Decimal) : Bytes :=
  natBytes p.whole ++ 46 :: p.fraction.map (48 + ·)

def targetBytes (qs : List Nat) : Bytes :=
  qs.flatMap fun q => 32 :: natBytes q

def coordinateBytes : List Nat → Bytes
  | [] => []
  | q :: qs => natBytes q ++ qs.flatMap (fun q => [44, 32] ++ natBytes q)

def referenceBytes (rs : List Nat) : Bytes :=
  rs.flatMap fun r => [32, 114, 101, 99, 91, 45] ++ natBytes r ++ [93]

def Command.bytes : Command → Bytes
  | .resetZ qs => [82] ++ targetBytes qs
  | .resetX qs => [82, 88] ++ targetBytes qs
  | .measureZ qs => [77] ++ targetBytes qs
  | .measureX qs => [77, 88] ++ targetBytes qs
  | .cx ps => [67, 88] ++ targetBytes (pairTargets ps)
  | .xError p qs => [88, 95, 69, 82, 82, 79, 82, 40] ++ p.bytes ++ [41] ++ targetBytes qs
  | .zError p qs => [90, 95, 69, 82, 82, 79, 82, 40] ++ p.bytes ++ [41] ++ targetBytes qs
  | .depolarize1 p qs =>
      [68, 69, 80, 79, 76, 65, 82, 73, 90, 69, 49, 40] ++ p.bytes ++ [41] ++ targetBytes qs
  | .depolarize2 p ps =>
      [68, 69, 80, 79, 76, 65, 82, 73, 90, 69, 50, 40] ++ p.bytes ++ [41] ++ targetBytes (pairTargets ps)
  | .detector cs rs =>
      [68, 69, 84, 69, 67, 84, 79, 82, 40] ++ coordinateBytes cs ++ [41] ++ referenceBytes rs
  | .observable n rs =>
      [79, 66, 83, 69, 82, 86, 65, 66, 76, 69, 95, 73, 78, 67, 76, 85, 68, 69, 40] ++
        natBytes n ++ [41] ++ referenceBytes rs
  | .tick => [84, 73, 67, 75]

def programBytes (cs : List Command) : Bytes :=
  cs.flatMap fun c => c.bytes ++ [10]

theorem programBytes_append (a b : List Command) :
    programBytes (a ++ b) = programBytes a ++ programBytes b := by
  simp [programBytes, List.flatMap_append]

theorem join_bytes (a b : List Command) (s t : Bytes)
    (ha : programBytes a = s) (hb : programBytes b = t) :
    programBytes (a ++ b) = s ++ t := by
  rw [programBytes_append, ha, hb]

theorem join_wireValid (n : Nat) (a b : List Op)
    (ha : a.all (Op.wireValid n) = true) (hb : b.all (Op.wireValid n) = true) :
    (a ++ b).all (Op.wireValid n) = true := by
  simp [List.all_append, ha, hb]

/-! A source certificate states exact byte equality (including the absence of a
final newline in the frozen files), checked lowering with all counters, and
equality with the original frozen executable IR. It does not state quantum
adequacy, nor does it claim to implement all of Stim's input language. -/
structure ByteCertificate (bytes : Bytes) (ir : List Concrete.Op) where
  commands : List Command
  atoms : List Op
  finalCounters : Counters
  rendered : programBytes commands = bytes ++ [10]
  lowered : lowerProgram commands {} = some (finalCounters, atoms)
  erased : atoms.map Op.erase = ir

theorem ByteCertificate.run_eq {bytes : Bytes} {ir : List Concrete.Op}
    (c : ByteCertificate bytes ir) (faults : List Concrete.Fault) (s : Concrete.Frame) :
    Concrete.run faults (c.atoms.map Op.erase) s = Concrete.run faults ir s := by
  rw [c.erased]

#print axioms programBytes_append
#print axioms join_bytes
#print axioms join_wireValid
#print axioms ByteCertificate.run_eq
end PauliBridge.Source
