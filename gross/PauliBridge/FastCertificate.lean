import PauliBridge.FastBackward
namespace PauliBridge.Dual
open LeanBB

theorem checked_block_sound (ops : List (BoundedOp (2 ^ QD) (2 ^ RD)))
    (after before : PackedResponse QD RD) (rows : List LocalResponse)
    (checked : fastBackward ops after = (before, rows))
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate after.sem (Concrete.run fs (ops.map BoundedOp.erase) s) =
      evaluate before.sem s + contributions rows fs := by
  have hc := fastBackward_correct ops after
  calc
    _ = evaluate (backward ops after.sem).1 s +
          contributions (backward ops after.sem).2 fs :=
      backward_correct ops after.sem fs s
    _ = evaluate (fastBackward ops after).1.sem s +
          contributions (fastBackward ops after).2 fs := by rw [hc.1, hc.2]
    _ = _ := by rw [checked]

theorem checked_raw_block_sound (ops : List (BoundedOp (2 ^ QD) (2 ^ RD)))
    (raw : List Concrete.Op) (erased : ops.map BoundedOp.erase = raw)
    (after before : PackedResponse QD RD) (rows : List LocalResponse)
    (checked : fastBackward ops after = (before, rows))
    (fs : List Concrete.Fault) (s : Concrete.Frame) :
    evaluate after.sem (Concrete.run fs raw s) =
      evaluate before.sem s + contributions rows fs := by
  rw [← erased]
  exact checked_block_sound ops after before rows checked fs s

#print axioms checked_raw_block_sound
end PauliBridge.Dual
