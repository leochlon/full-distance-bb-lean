import PauliBridge.Concrete

namespace PauliBridge.Concrete

/- A sequential index validator. Every noise location occurs exactly once in
   increasing order; measurements use the next record slot; each annotation
   references only preceding records; detector indices are consecutive and raw.
   This checks the generated IR, not correspondence with the source bytes. -/
structure Cursor where
  records : Nat := 0
  detectors : Nat := 0
  locations : Nat := 0
  deriving DecidableEq, Repr

def indexStep (nq no : Nat) (s : Cursor) : Op → Option Cursor
  | .cx c t => if c < nq ∧ t < nq ∧ c ≠ t then some s else none
  | .reset q => if q < nq then some s else none
  | .mz q r | .mx q r =>
      if q < nq ∧ r = s.records then some { s with records := s.records + 1 } else none
  | .det d rs => if d = s.detectors ∧ rs.all (· < s.records) then
      some { s with detectors := s.detectors + 1 } else none
  | .obs o rs => if o < no ∧ rs.all (· < s.records) then some s else none
  | .noise loc kind q t =>
      if loc = s.locations ∧ kind < 4 ∧ q < nq ∧
          (kind = 3 → t < nq ∧ q ≠ t) then
        some { s with locations := s.locations + 1 } else none
  | .tick => some s

def checkIndices (nq no : Nat) (ops : List Op) (s : Cursor) : Option Cursor :=
  ops.foldl (fun acc op => acc.bind (fun c => indexStep nq no c op)) (some s)

theorem checkIndices_append (nq no : Nat) (a b : List Op) (s t : Cursor)
    (ha : checkIndices nq no a s = some t) :
    checkIndices nq no (a ++ b) s = checkIndices nq no b t := by
  simp only [checkIndices, List.foldl_append] at *
  rw [ha]

#print axioms checkIndices_append
end PauliBridge.Concrete
