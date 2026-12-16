import PauliBridge.AssemblyCore

namespace PauliBridge.Dual

def responseKeys (rs : List LocalResponse) : List (Nat × Nat) :=
  rs.map (fun r => (r.location, r.kind))

def noiseKey : Concrete.Op → Option (Nat × Nat)
  | .noise loc kind _ _ => some (loc, kind)
  | _ => none

def noiseKeys (ops : List Concrete.Op) : List (Nat × Nat) := ops.filterMap noiseKey

@[simp] theorem noiseKeys_append (a b : List Concrete.Op) :
    noiseKeys (a ++ b) = noiseKeys a ++ noiseKeys b := by
  exact List.filterMap_append

@[simp] theorem responseKeys_append (a b : List LocalResponse) :
    responseKeys (a ++ b) = responseKeys a ++ responseKeys b := by
  exact List.map_append

theorem backward_keys (ops : List (BoundedOp Q R)) (w : Response Q R) :
    responseKeys (backward ops w).2 = noiseKeys (ops.map BoundedOp.erase) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      simp only [responseKeys, noiseKeys] at ih
      cases op <;>
        simp only [backward, prependResponse, responseKeys, atNoise, List.map_cons,
          noiseKeys, List.filterMap_cons, BoundedOp.erase, noiseKey] <;>
        rw [ih]

theorem checked_noiseKeys
    (ops : List (BoundedOp (2 ^ QD) (2 ^ RD))) (raw : List Concrete.Op)
    (erased : ops.map BoundedOp.erase = raw)
    (after before : PackedResponse QD RD) (rows : List LocalResponse)
    (checked : fastBackward ops after = (before, rows)) :
    responseKeys rows = noiseKeys raw := by
  have h := backward_keys ops after.sem
  rw [← (fastBackward_correct ops after).2, checked, erased] at h
  exact h

theorem join_keys {a b : List Concrete.Op} {ra rb : List LocalResponse}
    (left : responseKeys ra = noiseKeys a) (right : responseKeys rb = noiseKeys b) :
    responseKeys (ra ++ rb) = noiseKeys (a ++ b) := by
  rw [responseKeys_append, noiseKeys_append, left, right]

theorem supported_iff_key (ops : List Concrete.Op) (f : Concrete.Fault) :
    Concrete.supported ops f = true ↔
      ∃ key ∈ noiseKeys ops, key.1 = f.location ∧ Concrete.allowed key.2 f.pauli = true := by
  induction ops with
  | nil => simp [Concrete.supported, noiseKeys]
  | cons op ops ih =>
      cases op <;>
        simp [Concrete.supported, noiseKeys, noiseKey, List.any_cons] at * <;>
        simp_all

theorem supported_iff_response (ops : List Concrete.Op) (rows : List LocalResponse)
    (keys : responseKeys rows = noiseKeys ops) (f : Concrete.Fault) :
    Concrete.supported ops f = true ↔
      ∃ r ∈ rows, r.location = f.location ∧ Concrete.allowed r.kind f.pauli = true := by
  rw [supported_iff_key, ← keys]
  simp only [responseKeys, List.mem_map]
  constructor
  · rintro ⟨key, ⟨r, hr, rfl⟩, hl, hp⟩
    exact ⟨r, hr, hl, hp⟩
  · rintro ⟨r, hr, hl, hp⟩
    exact ⟨(r.location, r.kind), ⟨r, hr, rfl⟩, hl, hp⟩

#print axioms checked_noiseKeys
#print axioms supported_iff_response
end PauliBridge.Dual
