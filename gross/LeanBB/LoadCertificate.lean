import LeanBB.Checker
import Lean

open Lean Elab Term
namespace LeanBB.CertificateLoader

def ctor (s : String) : Expr :=
  mkConst (Name.str (Name.str (Name.str .anonymous "LeanBB") "Certificate") s)

def getByte (data : ByteArray) (pos : Nat) : Except String (Nat × Nat) :=
  if pos < data.size then .ok (data[pos]!.toNat, pos + 1) else .error "Truncated certificate"

def getVarNat (data : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let mut pos := pos
  let mut value := 0
  let mut factor := 1
  for _ in List.range 10 do
    let (b, p) ← getByte data pos
    pos := p
    value := value + (b % 128) * factor
    if b < 128 then return (value, pos)
    factor := factor * 128
  .error "Certificate integer exceeds format limit"

partial def parse (data : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  let (kind, pos) ← getByte data pos
  match kind with
  | 0 => return (ctor "closed", pos)
  | 1 =>
      let (r, pos) ← getVarNat data pos
      return (mkApp (ctor "emptyRow") (toExpr r), pos)
  | 2 =>
      let (n, pos) ← getVarNat data pos
      let mut pos := pos
      let mut rows := []
      for _ in List.range n do
        let (r, p) ← getVarNat data pos
        pos := p
        rows := r :: rows
      return (mkApp (ctor "packing") (toExpr rows.reverse), pos)
  | 3 =>
      let (i, pos) ← getVarNat data pos
      let (a, pos) ← parse data pos
      let (b, pos) ← parse data pos
      return (mkApp3 (ctor "branch") (toExpr i) a b, pos)
  | 5 =>
      let (D, pos) ← getVarNat data pos
      let (n, pos) ← getVarNat data pos
      let mut pos := pos
      let mut weights : List (Nat × Nat) := []
      for _ in List.range n do
        let (r, p) ← getVarNat data pos
        let (w, p) ← getVarNat data p
        pos := p
        weights := (r,w) :: weights
      return (mkApp2 (ctor "weighted") (toExpr weights.reverse) (toExpr D), pos)
  | _ => .error s!"Unknown or failing certificate record {kind}"

elab "certificateFromFile " path:str : term => do
  let bytes ← IO.FS.readBinFile path.getString
  match parse bytes 0 with
  | .error e => throwError e
  | .ok (expr, pos) =>
      unless pos == bytes.size do throwError "Trailing bytes in certificate"
      return expr

end LeanBB.CertificateLoader
