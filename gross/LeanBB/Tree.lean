import Std
namespace LeanBB
inductive LookupTree (α : Type) where
  | leaf (value : α)
  | node (even odd : LookupTree α)

def LookupTree.get (tree : LookupTree α) (i : Nat) : α :=
  match tree with
  | .leaf x => x
  | .node even odd =>
      if i % 2 = 0 then even.get (i / 2) else odd.get (i / 2)

end LeanBB
