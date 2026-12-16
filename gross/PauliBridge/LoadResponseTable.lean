import Lean
import PauliBridge.FastCertificate

open Lean Elab Term

namespace PauliBridge.Dual.Loader

def ident (s : String) : Name := (s.splitOn ".").foldl Name.str .anonymous

def pairExpr (a b : Nat) : Expr :=
  let xn := Lean.mkConst (ident "LeanBB.XorNat")
  mkApp4 (Lean.mkConst (ident "Prod.mk") [Level.zero, Level.zero]) xn xn (mkNatLit a) (mkNatLit b)

/-- This loader constructs ordinary closed constructor terms. It supplies no
    theorem or axiom: every generated transition is checked separately by
    the Lean kernel. This follows the existing LeanBB.LoadLookup approach. -/
partial def makeTable (xs : Array (Nat × Nat)) (start stride depth : Nat) : Expr :=
  let ty := Lean.mkConst (ident "LeanBB.Effect")
  let count := 2 ^ depth
  let allZero := (List.range count).all (fun j => xs[start + stride*j]! == (0,0))
  if allZero then
    mkApp3 (Lean.mkConst (ident "PauliBridge.Dual.Table.fill")) ty (mkNatLit depth) (pairExpr 0 0)
  else if depth = 0 then
    let v := xs[start]!
    mkApp2 (Lean.mkConst (ident "PauliBridge.Dual.Table.leaf")) ty (pairExpr v.1 v.2)
  else
    mkApp4 (Lean.mkConst (ident "PauliBridge.Dual.Table.node")) ty (mkNatLit (depth-1))
      (makeTable xs start (2*stride) (depth-1))
      (makeTable xs (start+stride) (2*stride) (depth-1))

def parsePair (line : String) : Except String (Nat × Nat) := do
  let fields := (line.splitOn " ").filter (fun t => !t.isEmpty)
  match fields with
  | [a,b] =>
      match a.toNat?, b.toNat? with
      | some x, some y => return (x,y)
      | _, _ => throw "Expected two natural numbers"
  | _ => throw "Expected two fields"

elab "packedResponseFromFile " path:str : term => do
  let raw ← IO.FS.readFile path.getString
  let lines := (raw.splitOn "\n").map (fun s => s.trimAscii.toString) |>.filter (fun s => !s.isEmpty)
  let header :: body := lines | throwError "Empty packed-response data"
  let (qd,rd) ← match parsePair header with
    | .ok pair => pure pair
    | .error msg => throwError "{msg}"
  if qd > 18 || rd > 18 then throwError "Packed-response depth too large"
  let mut values : Array (Nat × Nat) := #[]
  for line in body do
    match parsePair line with
    | .ok pair => values := values.push pair
    | .error msg => throwError "{msg}"
  let nq := 2^qd
  let nr := 2^rd
  if values.size != 2*nq + nr then throwError "Packed-response length mismatch"
  return mkApp5 (Lean.mkConst (ident "PauliBridge.Dual.PackedResponse.mk")) (mkNatLit qd) (mkNatLit rd)
    (makeTable values 0 1 qd)
    (makeTable values nq 1 qd)
    (makeTable values (2*nq) 1 rd)

end PauliBridge.Dual.Loader
