
import Lean
import LeanBB.Tree
open Lean Elab Term

namespace LeanBB.LookupLoader

def ident (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

partial def makeTree (type : Expr) (xs : Array Expr) (start stride count : Nat) : Expr :=
  if count = 1 then
    mkApp2 (mkConst (ident "LeanBB.LookupTree.leaf")) type xs[start]!
  else
    mkApp3 (mkConst (ident "LeanBB.LookupTree.node")) type
      (makeTree type xs start (2*stride) ((count+1)/2))
      (makeTree type xs (start+stride) (2*stride) (count/2))

elab "lookupOptionNatFromFile " path:str : term => do
  let raw ← IO.FS.readFile path.getString
  let mut vals : Array Expr := #[]
  for line in raw.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty do
      if line = "-" then
        vals := vals.push (toExpr (none : Option Nat))
      else
        match line.toNat? with
        | none => throwError "Invalid natural-number lookup data"
        | some n => vals := vals.push (toExpr (some n : Option Nat))
  if vals.isEmpty then throwError "Empty lookup data"
  let type := mkApp (mkConst (ident "Option") [Level.zero]) (mkConst (ident "Nat"))
  return makeTree type vals 0 1 vals.size

end LeanBB.LookupLoader
