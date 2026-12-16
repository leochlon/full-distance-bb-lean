import LeanBB.LoadLookup
open Lean Elab Term
namespace LeanBB.LookupLoader
elab "lookupNatFromFile " path:str : term => do
  let raw ← IO.FS.readFile path.getString
  let mut vals : Array Expr := #[]
  for line in raw.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty do
      match line.toNat? with
      | none => throwError "Invalid natural-number lookup data"
      | some n => vals := vals.push (toExpr n)
  if vals.isEmpty then throwError "Empty lookup data"
  return makeTree (Lean.mkConst (ident "Nat")) vals 0 1 vals.size
end LeanBB.LookupLoader
