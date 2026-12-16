import PauliBridge.SourceAST

namespace PauliBridge.Source

def Op.wireValid (n : Nat) : Op → Bool
  | .cx c t => c < n && t < n && c != t
  | .resetZ q | .resetX q => q < n
  | .mz q _ | .mx q _ => q < n
  | .det _ _ | .obs _ _ | .tick => true
  | .noise _ kind q t => q < n && t < n && kind < 4 && (kind != 3 || q != t)

theorem wireValid_of_mem {n : Nat} {ops : List Op}
    (h : ops.all (Op.wireValid n) = true) {op : Op} (hm : op ∈ ops) :
    op.wireValid n = true := by
  exact List.all_eq_true.mp h op hm

#print axioms wireValid_of_mem
end PauliBridge.Source
