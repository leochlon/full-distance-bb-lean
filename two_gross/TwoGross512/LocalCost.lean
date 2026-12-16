import TwoGross512.Sparse

set_option maxHeartbeats 0
namespace TwoGross512
open LeanBB

abbrev Signature := Nat × Nat

def sigData (s : Multiset Signature) : XorNat := (s.map (fun a => (a.1 : XorNat))).sum
def sigFlag (s : Multiset Signature) : XorNat := (s.map (fun a => (a.2 : XorNat))).sum

structure LocalRule (targetN : Nat) (target : Nat → Effect) where
  allowed : List Signature
  hom : XorNat →+ Effect
  rep : Nat → Multiset Nat
  valid : ∀ e, Valid targetN (rep e)
  related : ∀ e, effect target (rep e) = hom e
  zero : (rep 0).card = 0
  maxCost : ∀ e, (rep e).card ≤ 3
  single : ∀ a ∈ allowed, a.2 = 0 → (rep a.1).card ≤ 1
  pair : ∀ a ∈ allowed, ∀ b ∈ allowed,
    a.2 ^^^ b.2 = 0 → (rep (a.1 ^^^ b.1)).card ≤ 2

theorem LocalRule.group_cost {targetN : Nat} {target : Nat → Effect}
    (r : LocalRule targetN target) (s : Multiset Signature)
    (allowed : ∀ a ∈ s, a ∈ r.allowed)
    (silent : sigFlag s = 0) : (r.rep (sigData s)).card ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simpa [sigData, r.zero]
  | @cons a rest _ =>
    induction rest using Multiset.induction_on with
    | empty =>
      have ha := allowed a (by simp)
      have hf : a.2 = 0 := by simpa [sigFlag] using silent
      simpa [sigData] using r.single a ha hf
    | @cons b rest _ =>
      induction rest using Multiset.induction_on with
      | empty =>
        have ha := allowed a (by simp)
        have hb := allowed b (by simp)
        have hf : a.2 ^^^ b.2 = 0 := by
          have hh : Nat.xor a.2 b.2 = 0 := by
            simpa only [sigFlag, Multiset.map_cons, Multiset.map_zero,
              Multiset.sum_cons, Multiset.sum_zero, add_zero] using silent
          exact hh
        simpa [sigData] using r.pair a ha b hb hf
      | @cons c rest _ =>
        have h := r.maxCost (sigData (a ::ₘ b ::ₘ c ::ₘ rest))
        simp only [Multiset.card_cons]
        omega

#print axioms LocalRule.group_cost
end TwoGross512
