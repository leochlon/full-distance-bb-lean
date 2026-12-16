import TwoGross512.Sparse
import LeanBB.Tree

set_option maxHeartbeats 0
namespace TwoGross512
open LeanBB

def sparseColumnCheck (detectors observables : Nat) (images : Nat → XorNat)
    (target : FaultModel) (src : List Nat × Nat) (image : Option Nat) : Bool :=
  src.1.all (fun r => r < detectors) &&
  src.2 < 2^observables &&
  match image with
  | none => sparseImage images src.1 == 0 && src.2 == 0
  | some j => j < target.faultCount &&
      sparseImage images src.1 == (target.column j).1 && src.2 == (target.column j).2

theorem sparseColumnCheck_none (detectors observables : Nat) (images : Nat → XorNat)
    (target : FaultModel) (src : List Nat × Nat)
    (checked : sparseColumnCheck detectors observables images target src none = true) :
    effectHom (sparseHom detectors images) (sparseBits src.1, src.2) = 0 := by
  simp only [sparseColumnCheck, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at checked
  have hr := sparseHom_bits detectors images src.1 checked.1.1
  exact Prod.ext (hr.trans checked.2.1) checked.2.2

theorem sparseColumnCheck_some (detectors observables : Nat) (images : Nat → XorNat)
    (target : FaultModel) (src : List Nat × Nat) (j : Nat)
    (checked : sparseColumnCheck detectors observables images target src (some j) = true) :
    j < target.faultCount ∧
      effectHom (sparseHom detectors images) (sparseBits src.1, src.2) = target.column j := by
  simp only [sparseColumnCheck, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at checked
  have hr := sparseHom_bits detectors images src.1 checked.1.1
  exact ⟨checked.2.1.1, Prod.ext (hr.trans checked.2.1.2) checked.2.2⟩

structure CertifiedBlock (detectors observables : Nat) (images : Nat → XorNat)
    (target : FaultModel) where
  size : Nat
  columns : LookupTree (List Nat × Nat)
  image : LookupTree (Option Nat)
  checked : ∀ j, j < size →
    sparseColumnCheck detectors observables images target (columns.get j) (image.get j) = true

def combinedRaw {detectors observables : Nat} {images : Nat → XorNat} {target : FaultModel}
    (blocks : LookupTree (CertifiedBlock detectors observables images target))
    (blockSize : Nat) (i : Nat) : List Nat × Nat :=
  (blocks.get (i / blockSize)).columns.get (i % blockSize)

def combinedModel {detectors observables : Nat} {images : Nat → XorNat} {target : FaultModel}
    (blocks : LookupTree (CertifiedBlock detectors observables images target))
    (blockSize count : Nat) : FaultModel where
  faultCount := count
  column := fun i => (sparseBits (combinedRaw blocks blockSize i).1,
    (combinedRaw blocks blockSize i).2)
  detectorCount := detectors
  observableCount := observables

def combinedProjection {detectors observables : Nat} {images : Nat → XorNat} {target : FaultModel}
    (blocks : LookupTree (CertifiedBlock detectors observables images target))
    (blockSize count : Nat) (positive : 0 < blockSize)
    (sizes : ∀ i, i < count →
      i % blockSize < (blocks.get (i / blockSize)).size) :
    ColumnProjection count target.faultCount
      (combinedModel blocks blockSize count).effects target.effects where
  syndrome := sparseHom detectors images
  image := fun i => (blocks.get (i / blockSize)).image.get (i % blockSize)
  related := by
    intro i hi
    have checked := (blocks.get (i / blockSize)).checked (i % blockSize) (sizes i hi)
    cases he : (blocks.get (i / blockSize)).image.get (i % blockSize) with
    | none =>
      exact sparseColumnCheck_none detectors observables images target
        (combinedRaw blocks blockSize i) (by simpa only [he] using checked)
    | some j =>
      exact sparseColumnCheck_some detectors observables images target
        (combinedRaw blocks blockSize i) j (by simpa only [he] using checked)

#print axioms combinedProjection
end TwoGross512
