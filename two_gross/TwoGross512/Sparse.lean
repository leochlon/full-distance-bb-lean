import LeanBB.Morphisms
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Finset.Range

set_option maxHeartbeats 0
namespace TwoGross512
open LeanBB
instance : DecidableEq XorNat := inferInstanceAs (DecidableEq Nat)
instance : BEq XorNat := inferInstanceAs (BEq Nat)
instance : LawfulBEq XorNat := inferInstanceAs (LawfulBEq Nat)

def bitImageHom (i : Nat) (value : XorNat) : XorNat →+ XorNat where
  toFun := fun x => if Nat.testBit x i then value else 0
  map_zero' := by simp
  map_add' := by
    intro a b
    change (if Nat.testBit (Nat.xor a b) i then value else 0) =
      (if Nat.testBit a i then value else 0) + (if Nat.testBit b i then value else 0)
    have hx : Nat.testBit (Nat.xor a b) i = Bool.xor (Nat.testBit a i) (Nat.testBit b i) := Nat.testBit_xor a b i
    rw [hx]
    cases ha : Nat.testBit a i <;> cases hb : Nat.testBit b i <;>
      simp [ha, hb]
    exact (Nat.xor_self value).symm

def sparseHom (n : Nat) (images : Nat → XorNat) : XorNat →+ XorNat :=
  ∑ i ∈ Finset.range n, bitImageHom i (images i)

theorem sparseHom_basis (n : Nat) (images : Nat → XorNat) (i : Nat) (hi : i < n) :
    sparseHom n images ((2:Nat)^i) = images i := by
  rw [sparseHom, AddMonoidHom.finset_sum_apply]
  calc
    (∑ j ∈ Finset.range n, bitImageHom j (images j) ((2:Nat)^i)) =
        bitImageHom i (images i) ((2:Nat)^i) := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        simp [bitImageHom, Nat.testBit_two_pow, Ne.symm hji]
      · intro h
        exact False.elim (h (Finset.mem_range.mpr hi))
    _ = images i := by simp [bitImageHom, Nat.testBit_two_pow]

def sparseBits (rows : List Nat) : XorNat :=
  (rows.map (fun i => (show XorNat from ((2:Nat)^i)))).sum

def sparseImage (images : Nat → XorNat) (rows : List Nat) : XorNat :=
  (rows.map images).sum

theorem sparseHom_bits (n : Nat) (images : Nat → XorNat) (rows : List Nat)
    (valid : ∀ i ∈ rows, i < n) :
    sparseHom n images (sparseBits rows) = sparseImage images rows := by
  induction rows with
  | nil => simp [sparseBits, sparseImage]
  | cons i rows ih =>
    have hi := valid i (by simp)
    have hr : ∀ j ∈ rows, j < n := fun j hj => valid j (by simp [hj])
    simp only [sparseBits, sparseImage, List.map_cons, List.sum_cons] at *
    rw [map_add, sparseHom_basis n images i hi, ih hr]

def effectMap (columns : Nat → Effect) : Multiset Nat →+ Effect where
  toFun := effect columns
  map_zero' := effect_zero columns
  map_add' := effect_add columns

def valueMap (columns : Nat → XorNat) : Multiset Nat →+ XorNat where
  toFun := fun s => (s.map columns).sum
  map_zero' := by simp
  map_add' := by intro a b; simp

theorem map_effect_eq (source : Nat → Effect) (f : Effect →+ XorNat)
    (values : Nat → XorNat) (s : Multiset Nat)
    (related : ∀ i ∈ s, f (source i) = values i) :
    f (effect source s) = valueMap values s := by
  induction s using Multiset.induction_on with
  | empty => simp [valueMap]
  | @cons i s ih =>
    have hi := related i (by simp)
    have hs : ∀ j ∈ s, f (source j) = values j := fun j hj => related j (by simp [hj])
    simpa [valueMap, effect_cons, hi] using congrArg (fun x => values i + x) (ih hs)

theorem map_effect_eq_effect (source target : Nat → Effect) (f : Effect →+ Effect)
    (s : Multiset Nat) (related : ∀ i ∈ s, f (source i) = target i) :
    f (effect source s) = effect target s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have hi := related i (by simp)
    have hs : ∀ j ∈ s, f (source j) = target j := fun j hj => related j (by simp [hj])
    simp only [effect_cons, map_add, hi, ih hs]

#print axioms sparseHom_bits
end TwoGross512
