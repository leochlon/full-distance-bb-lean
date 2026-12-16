import PauliBridge.Backward
import PauliBridge.ResponseTable

namespace PauliBridge.Dual
open LeanBB

theorem response_ext (a b : Response Q R)
    (hx : a.x = b.x) (hz : a.z = b.z) (hr : a.record = b.record) : a = b := by
  cases a; cases b
  simp_all

def Table.addMany (t : Table Effect d) (rs : List (Fin (2 ^ d))) (e : Effect) :
    Table Effect d := rs.foldl (fun u r => u.bump r e) t

theorem Table.function_addMany (t : Table Effect d) (rs : List (Fin (2 ^ d))) (e : Effect) :
    (t.addMany rs e).function = Dual.addMany t.function rs e := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
      change ((t.bump r e).addMany rs e).function = Dual.addMany (addAt t.function r e) rs e
      rw [ih, Table.function_bump]

structure PackedResponse (QD RD : Nat) where
  x : Table Effect QD
  z : Table Effect QD
  record : Table Effect RD

def PackedResponse.sem (w : PackedResponse QD RD) : Response (2 ^ QD) (2 ^ RD) :=
  ⟨w.x.function, w.z.function, w.record.function⟩

def PackedResponse.final (QD RD : Nat) : PackedResponse QD RD :=
  ⟨Table.fill QD 0, Table.fill QD 0, Table.fill RD 0⟩

theorem PackedResponse.final_sem (QD RD : Nat) :
    (final QD RD).sem = finalResponse (2 ^ QD) (2 ^ RD) := by
  apply response_ext <;> funext i <;>
    simp [sem, final, finalResponse, Table.function]

def PackedResponse.pull (w : PackedResponse QD RD) :
    BoundedOp (2 ^ QD) (2 ^ RD) → PackedResponse QD RD
  | .cx c t => ⟨w.x.bump c (w.x.get t.val), w.z.bump t (w.z.get c.val), w.record⟩
  | .reset q => ⟨w.x.bump q (w.x.get q.val), w.z.bump q (w.z.get q.val), w.record⟩
  | .mz q r => ⟨w.x.bump q (w.record.get r.val), w.z, w.record.bump r (w.record.get r.val)⟩
  | .mx q r => ⟨w.x, w.z.bump q (w.record.get r.val), w.record.bump r (w.record.get r.val)⟩
  | .det d rs => {w with record := w.record.addMany rs (detBasis d)}
  | .obs o rs => {w with record := w.record.addMany rs (obsBasis o)}
  | .noise _ _ _ _ => w
  | .tick => w

theorem PackedResponse.pull_sem (w : PackedResponse QD RD)
    (op : BoundedOp (2 ^ QD) (2 ^ RD)) :
    (w.pull op).sem = Dual.pull w.sem op := by
  cases op <;>
    apply response_ext <;>
    simp [PackedResponse.pull, Dual.pull, sem, pullCX, pullReset, pullMZ, pullMX,
      pullRecords, Table.function_bump, Table.function_addMany, Table.function]

/-- Executable version of backward propagation. Each gate updates only the
    affected logarithmic tree paths; full-frame scans are unnecessary. -/
def fastBackward : List (BoundedOp (2 ^ QD) (2 ^ RD)) →
    PackedResponse QD RD → PackedResponse QD RD × List LocalResponse
  | [], w => (w, [])
  | op :: ops, w =>
      let rest := fastBackward ops w
      (rest.1.pull op, prependResponse rest.1.sem op rest.2)

theorem fastBackward_correct (ops : List (BoundedOp (2 ^ QD) (2 ^ RD)))
    (w : PackedResponse QD RD) :
    (fastBackward ops w).1.sem = (backward ops w.sem).1 ∧
      (fastBackward ops w).2 = (backward ops w.sem).2 := by
  induction ops with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
      constructor
      · change ((fastBackward ops w).1.pull op).sem =
          Dual.pull (backward ops w.sem).1 op
        rw [PackedResponse.pull_sem, ih.1]
      · change prependResponse (fastBackward ops w).1.sem op (fastBackward ops w).2 =
          prependResponse (backward ops w.sem).1 op (backward ops w.sem).2
        rw [ih.1, ih.2]

theorem readout_from_fast_backward (ops : List (BoundedOp (2 ^ QD) (2 ^ RD)))
    (fs : List Concrete.Fault) :
    output (Concrete.run fs (ops.map BoundedOp.erase) Concrete.Linear.zero) =
      contributions (fastBackward ops (PackedResponse.final QD RD)).2 fs := by
  rw [(fastBackward_correct ops (PackedResponse.final QD RD)).2, PackedResponse.final_sem]
  exact readout_from_backward ops fs

#print axioms PackedResponse.pull_sem
#print axioms fastBackward_correct
#print axioms readout_from_fast_backward

end PauliBridge.Dual
