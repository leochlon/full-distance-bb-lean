import LeanBB.LoadLookup
open Lean Elab Term
namespace LeanBB.LookupLoader

elab "lookupPairNatFromFile " path:str : term => do
  let raw ← IO.FS.readFile path.getString
  let mut vals : Array Expr := #[]
  for line in raw.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty do
      match line.splitOn " " with
      | [a,b] =>
        match a.toNat?, b.toNat? with
        | some x, some y => vals := vals.push (toExpr (x,y))
        | _, _ => throwError "Invalid natural-number pair data"
      | _ => throwError "Invalid pair data"
  if vals.isEmpty then throwError "Empty pair lookup data"
  let nat := Lean.mkConst (ident "Nat")
  let type := mkApp2 (mkConst (ident "Prod") [Level.zero,Level.zero]) nat nat
  return makeTree type vals 0 1 vals.size

end LeanBB.LookupLoader
