import PauliBridge.PackedLinearity
import LeanBB.XorSpace

namespace PauliBridge.Dual
open LeanBB
open scoped BigOperators

@[simp] theorem effect_self (e : Effect) : e + e = 0 := by
  exact Prod.ext (xorNat_self e.1) (xorNat_self e.2)

def select (b : Bool) (e : Effect) : Effect := if b then e else 0

@[simp] theorem select_false (e : Effect) : select false e = 0 := rfl
@[simp] theorem select_true (e : Effect) : select true e = e := rfl
@[simp] theorem select_zero (b : Bool) : select b 0 = 0 := by cases b <;> rfl

theorem select_add (b : Bool) (e f : Effect) :
    select b (e + f) = select b e + select b f := by cases b <;> simp [select]

theorem select_xor (a b : Bool) (e : Effect) :
    select (Bool.xor a b) e = select a e + select b e := by
  cases a <;> cases b <;> simp [select]

def dot {n : Nat} (w : Fin n → Effect) (v : Nat) : Effect :=
  ∑ i, select (v.testBit i.val) (w i)

@[simp] theorem dot_zero_weights {n : Nat} (v : Nat) :
    dot (fun _ : Fin n => 0) v = 0 := by simp [dot]

@[simp] theorem dot_zero_value {n : Nat} (w : Fin n → Effect) : dot w 0 = 0 := by
  simp [dot]

theorem dot_add {n : Nat} (w u : Fin n → Effect) (v : Nat) :
    dot (fun i => w i + u i) v = dot w v + dot u v := by
  simp only [dot, select_add, Finset.sum_add_distrib]

def single {n : Nat} (q : Fin n) (e : Effect) (i : Fin n) : Effect :=
  if i = q then e else 0

theorem dot_single {n : Nat} (q : Fin n) (e : Effect) (v : Nat) :
    dot (single q e) v = select (v.testBit q.val) e := by
  classical
  have per (i : Fin n) :
      select (v.testBit i.val) (single q e i) =
        if i = q then select (v.testBit q.val) e else 0 := by
    by_cases h : i = q
    · subst i; simp [single]
    · simp [single, h]
  simp only [dot, per]
  simp

def addAt {n : Nat} (w : Fin n → Effect) (q : Fin n) (e : Effect) :
    Fin n → Effect := fun i => w i + single q e i

theorem dot_addAt {n : Nat} (w : Fin n → Effect) (q : Fin n) (e : Effect) (v : Nat) :
    dot (addAt w q e) v = dot w v + select (v.testBit q.val) e := by
  unfold addAt
  rw [dot_add, dot_single]

theorem dot_flip {n : Nat} (w : Fin n → Effect) (q : Fin n) (v : Nat) (b : Bool) :
    dot w (Concrete.flip v q.val b) = dot w v + select b (w q) := by
  classical
  have per (i : Fin n) :
      select ((Concrete.flip v q.val b).testBit i.val) (w i) =
        select (v.testBit i.val) (w i) +
          if i = q then select b (w q) else 0 := by
    rw [Concrete.Linear.flip_bit]
    by_cases h : i = q
    · subst i
      simp [select_xor]
    · have hi : i.val ≠ q.val := fun hh => h (Fin.ext hh)
      simp only [if_neg h, if_neg hi, add_zero]
  simp only [dot, per, Finset.sum_add_distrib]
  simp

theorem dot_clear {n : Nat} (w : Fin n → Effect) (q : Fin n) (v : Nat) :
    dot w (Concrete.clear v q.val) =
      dot w v + select (v.testBit q.val) (w q) := dot_flip w q v _

#print axioms dot_addAt
#print axioms dot_flip
#print axioms dot_clear

end PauliBridge.Dual
