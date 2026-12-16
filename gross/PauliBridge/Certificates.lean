import PauliBridge.WellFormed

namespace PauliBridge.Concrete

theorem join_run {fs : List Fault} {a b : List Op} {s t u : Frame}
    (ha : run fs a s = t) (hb : run fs b t = u) :
    run fs (a ++ b) s = u := by rw [run_append, ha, hb]

theorem join_indices {nq no : Nat} {a b : List Op} {s t u : Cursor}
    (ha : checkIndices nq no a s = some t)
    (hb : checkIndices nq no b t = some u) :
    checkIndices nq no (a ++ b) s = some u := by
  rw [checkIndices_append nq no a b s t ha, hb]

theorem support_left {a b : List Op} {f : Fault}
    (h : supported a f = true) : supported (a ++ b) f = true := by
  simp [supported, List.any_append] at *
  exact Or.inl h

theorem support_right {a b : List Op} {f : Fault}
    (h : supported b f = true) : supported (a ++ b) f = true := by
  simp [supported, List.any_append] at *
  exact Or.inr h

#print axioms join_run
#print axioms join_indices
#print axioms support_left
#print axioms support_right
end PauliBridge.Concrete
