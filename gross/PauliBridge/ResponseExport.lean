import PauliBridge.ProjectedTransfer
import PauliBridge.Backward

namespace PauliBridge.ResponseExport
open LeanBB
open Concrete.Linear
open Dual

/-- A whole physical alternative is either jointly zero after projection or
    exactly one valid target column. Its cost is never its Pauli support size. -/
def Related (dst : FaultModel) (e : Nat × Nat) (image : Option Nat) : Prop :=
  match image with
  | none => e = (0, 0)
  | some j => j < dst.faultCount ∧ e = dst.column j

def effectCheck (dst : FaultModel) (e : Nat × Nat) (image : Option Nat) : Bool :=
  match image with
  | none => e.1 == 0 && e.2 == 0
  | some j => j < dst.faultCount && e.1 == (dst.column j).1 && e.2 == (dst.column j).2

def rowCheck (projection : SyndromeMap) (dst : FaultModel)
    (row : LocalResponse) (labels : List (Option Nat)) : Bool :=
  (List.range 16).all fun p =>
    if Concrete.allowed row.kind p then
      effectCheck dst (projection.effect (row.apply p)) (labels.getD p none)
    else true

def rowsCheck (projection : SyndromeMap) (dst : FaultModel) :
    List LocalResponse → List (List (Option Nat)) → Bool
  | [], [] => true
  | row :: rows, labels :: rest => rowCheck projection dst row labels &&
      rowsCheck projection dst rows rest
  | _, _ => false

def Covers (projection : SyndromeMap) (dst : FaultModel) (row : LocalResponse) : Prop :=
  ∀ p, Concrete.allowed row.kind p = true →
    ∃ image, Related dst (projection.effect (row.apply p)) image

theorem allowed_lt_sixteen (kind p : Nat) (h : Concrete.allowed kind p = true) : p < 16 := by
  unfold Concrete.allowed at h
  split at h <;> simp_all <;> omega

theorem effectCheck_sound (dst : FaultModel) (e : Nat × Nat) (image : Option Nat)
    (checked : effectCheck dst e image = true) : Related dst e image := by
  cases image with
  | none =>
      simp only [effectCheck, Bool.and_eq_true, beq_iff_eq] at checked
      exact Prod.ext checked.1 checked.2
  | some j =>
      simp only [effectCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
      exact ⟨checked.1.1, Prod.ext checked.1.2 checked.2⟩

theorem checked_row (projection : SyndromeMap) (dst : FaultModel)
    (row : LocalResponse) (labels : List (Option Nat))
    (checked : rowCheck projection dst row labels = true) : Covers projection dst row := by
  intro p hp
  have bound := allowed_lt_sixteen row.kind p hp
  have h := List.all_eq_true.mp checked p (List.mem_range.mpr bound)
  refine ⟨labels.getD p none, effectCheck_sound dst _ _ ?_⟩
  simpa only [hp, if_true] using h

theorem checked_rows (projection : SyndromeMap) (dst : FaultModel)
    (rows : List LocalResponse) (labels : List (List (Option Nat)))
    (checked : rowsCheck projection dst rows labels = true) :
    ∀ row ∈ rows, Covers projection dst row := by
  induction rows generalizing labels with
  | nil => simp
  | cons row rows ih =>
      cases labels with
      | nil => simp [rowsCheck] at checked
      | cons labels rest =>
          have hc : rowCheck projection dst row labels = true ∧
              rowsCheck projection dst rows rest = true := by
            simpa only [rowsCheck, Bool.and_eq_true] using checked
          intro r hr
          rcases List.mem_cons.mp hr with he | ht
          · subst r
            exact checked_row projection dst row labels hc.1
          · exact ih rest hc.2 r ht

theorem covers_append (projection : SyndromeMap) (dst : FaultModel)
    {a b : List LocalResponse}
    (left : ∀ row ∈ a, Covers projection dst row)
    (right : ∀ row ∈ b, Covers projection dst row) :
    ∀ row ∈ a ++ b, Covers projection dst row := by
  intro row hr
  rcases List.mem_append.mp hr with ha | hb
  · exact left row ha
  · exact right row hb

#print axioms checked_row
#print axioms checked_rows
#print axioms covers_append
end PauliBridge.ResponseExport
