import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanBB

def XorNat := Nat

instance : Zero XorNat := ⟨(0 : Nat)⟩
instance : Add XorNat := ⟨Nat.xor⟩
instance : Neg XorNat := ⟨id⟩

instance : AddCommGroup XorNat where
  add_assoc := Nat.xor_assoc
  zero_add := Nat.zero_xor
  add_zero := Nat.xor_zero
  neg_add_cancel := Nat.xor_self
  add_comm := Nat.xor_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem xorNat_add (a b : XorNat) : (a + b : XorNat) = (Nat.xor a b : Nat) := rfl
@[simp] theorem xorNat_zero : (0 : XorNat) = (0 : Nat) := rfl
@[simp] theorem xorNat_self (a : XorNat) : a + a = 0 := Nat.xor_self a

abbrev Effect := XorNat × XorNat

def effect (columns : Nat → Effect) (faults : Multiset Nat) : Effect :=
  (faults.map columns).sum

@[simp] theorem effect_zero (c : Nat → Effect) : effect c 0 = 0 := by
  simp [effect]

@[simp] theorem effect_add (c : Nat → Effect) (a b : Multiset Nat) :
    effect c (a + b) = effect c a + effect c b := by
  simp [effect]

@[simp] theorem effect_cons (c : Nat → Effect) (i : Nat) (s : Multiset Nat) :
    effect c (i ::ₘ s) = c i + effect c s := by
  simp [effect]

def Failure (c : Nat → Effect) (s : Multiset Nat) : Prop :=
  (effect c s).1 = 0 ∧ (effect c s).2 ≠ 0

def Valid (n : Nat) (s : Multiset Nat) : Prop :=
  ∀ i ∈ s, i < n

structure MinimumFailure (c : Nat → Effect) (n : Nat) (s : Multiset Nat) : Prop where
  valid : Valid n s
  failure : Failure c s
  minimal : ∀ t, Valid n t → t.card < s.card → ¬ Failure c t

theorem minimum_no_zero_subsum {c : Nat → Effect} {n : Nat} {s a : Multiset Nat}
    (h : MinimumFailure c n s) (ha : a ≤ s) (hne : a ≠ 0) :
    effect c a ≠ 0 := by
  intro hz
  obtain ⟨b, rfl⟩ := le_iff_exists_add.mp ha
  have hb : Valid n b := by
    intro i hi
    exact h.valid i (Multiset.mem_add.mpr (Or.inr hi))
  have hc : b.card < (a + b).card := by
    have hp : 0 < a.card := Multiset.card_pos.mpr hne
    simp only [Multiset.card_add]
    omega
  have he : effect c (a + b) = effect c b := by simp [hz]
  exact h.minimal b hb hc (by simpa only [Failure, he] using h.failure)

theorem minimum_no_short_replacement {c : Nat → Effect} {n : Nat}
    {s a : Multiset Nat} (h : MinimumFailure c n s) (ha : a ≤ s)
    (b : Multiset Nat) (hb : Valid n b) (hc : b.card < a.card)
    (he : effect c a = effect c b) : False := by
  obtain ⟨r, rfl⟩ := le_iff_exists_add.mp ha
  have hv : Valid n (b + r) := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact hb i hi
    · exact h.valid i (Multiset.mem_add.mpr (Or.inr hi))
  have hcard : (b + r).card < (a + r).card := by
    simp only [Multiset.card_add]
    omega
  have heq : effect c (a + r) = effect c (b + r) := by simp [he]
  exact h.minimal (b + r) hv hcard (by simpa only [Failure, heq] using h.failure)

theorem minimum_no_pair {c : Nat → Effect} {n : Nat} {s : Multiset Nat}
    (h : MinimumFailure c n s) (i j : Nat) (hp : i ::ₘ j ::ₘ 0 ≤ s)
    (hr : c i + c j = 0 ∨ ∃ k, k < n ∧ c i + c j = c k) : False := by
  rcases hr with hz | ⟨k, hk, he⟩
  · apply minimum_no_zero_subsum h hp (by simp)
    simpa [effect] using hz
  · apply minimum_no_short_replacement h hp (k ::ₘ 0)
    · intro v hv
      have : v = k := by simpa using hv
      simpa [this] using hk
    · simp
    · simpa [effect] using he

theorem failure_remainder_effect {c : Nat → Effect} {p s : Multiset Nat}
    (hf : Failure c (p + s)) : (effect c s).1 = (effect c p).1 := by
  have he : (effect c p).1 + (effect c s).1 = 0 := by
    simpa only [Failure, effect_add, Prod.fst_add] using hf.1
  have hx := congrArg (fun z : XorNat => (effect c p).1 + z) he
  simpa only [← add_assoc, xorNat_self, zero_add, add_zero] using hx

end LeanBB
