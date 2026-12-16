
import LeanBB.Threshold
import LeanBB.Model

set_option maxHeartbeats 0
namespace LeanBB

def shiftRightHom (k : Nat) : XorNat →+ XorNat where
  toFun := fun a => Nat.shiftRight a k
  map_zero' := by simp
  map_add' := by intro a b; exact Nat.shiftRight_xor_distrib

def maskHom (mask : Nat) : XorNat →+ XorNat where
  toFun := fun a => Nat.land a mask
  map_zero' := Nat.zero_and mask
  map_add' := by intro a b; exact Nat.and_xor_distrib_right

def effectHom (f : XorNat →+ XorNat) : Effect →+ Effect where
  toFun := fun a => (f a.1, a.2)
  map_zero' := Prod.ext f.map_zero rfl
  map_add' := by
    intro a b
    exact Prod.ext (f.map_add a.1 b.1) rfl

structure ColumnProjection (srcN dstN : Nat) (source target : Nat → Effect) where
  syndrome : XorNat →+ XorNat
  image : Nat → Option Nat
  related : ∀ i, i < srcN →
    match image i with
    | none => effectHom syndrome (source i) = 0
    | some j => j < dstN ∧ effectHom syndrome (source i) = target j

theorem projection_valid {srcN dstN : Nat} {source target : Nat → Effect}
    (p : ColumnProjection srcN dstN source target) (s : List Nat)
    (hv : ∀ i ∈ s, i < srcN) :
    Valid dstN (s.filterMap p.image : Multiset Nat) := by
  intro j hj
  have hj' : j ∈ s.filterMap p.image := by simpa using hj
  obtain ⟨i, hi, hij⟩ := List.mem_filterMap.mp hj'
  have hh := p.related i (hv i hi)
  simp only [hij] at hh
  exact hh.1

theorem projection_effect {srcN dstN : Nat} {source target : Nat → Effect}
    (p : ColumnProjection srcN dstN source target) (s : List Nat)
    (hv : ∀ i ∈ s, i < srcN) :
    effect target (s.filterMap p.image : Multiset Nat) =
      effectHom p.syndrome (effect source (s : Multiset Nat)) := by
  induction s with
  | nil =>
    change (0 : Effect) = effectHom p.syndrome 0
    exact (map_zero (effectHom p.syndrome)).symm
  | cons i s ih =>
    have hi := hv i (by simp)
    have hs : ∀ j ∈ s, j < srcN := fun j hj => hv j (by simp [hj])
    have hh := p.related i hi
    cases he : p.image i with
    | none =>
      simp only [he] at hh
      simpa [List.filterMap_cons, he, ← Multiset.cons_coe, effect_cons, hh] using ih hs
    | some j =>
      simp only [he] at hh
      simpa [List.filterMap_cons, he, ← Multiset.cons_coe, effect_cons, hh.2] using
        congrArg (fun v => target j + v) (ih hs)

def FaultModel.effects (m : FaultModel) : Nat → Effect := m.column

theorem totalEffect_eq_effect (m : FaultModel) (s : List Nat) :
    totalEffect m s = effect m.effects (s : Multiset Nat) := by
  have general : ∀ (xs : List Nat) (acc : Effect),
      xs.foldl (fun (a : Effect) i => a + (m.effects i : Effect)) acc =
        acc + effect m.effects (xs : Multiset Nat) := by
    intro xs
    induction xs with
    | nil => intro acc; simp [effect]
    | cons i xs ih =>
      intro acc
      change xs.foldl (fun (a : Effect) i => a + (m.effects i : Effect))
        (acc + (m.effects i : Effect)) =
          acc + effect m.effects (i ::ₘ (xs : Multiset Nat))
      rw [effect_cons, ih, add_assoc]
  have h := general s 0
  simpa only [zero_add] using h

theorem transfer_lower_bound (m : FaultModel) (target : Nat → Effect) (n d : Nat)
    (p : ColumnProjection m.faultCount n m.effects target)
    (lower : ∀ s, Valid n s → Failure target s → d ≤ s.card) :
    DistanceAtLeast m d := by
  intro s hf
  have valid := projection_valid p s hf.1
  have pe := projection_effect p s hf.1
  have hfull := totalEffect_eq_effect m s
  have hx : Failure target (s.filterMap p.image : Multiset Nat) := by
    constructor
    · have he := congrArg Prod.fst pe
      simpa only [effectHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        ← hfull, hf.2.1, map_zero] using he
    · have he := congrArg Prod.snd pe
      change (effect target ↑(s.filterMap p.image)).2 = (effect m.effects ↑s).2 at he
      rw [← hfull] at he
      exact he.trans_ne hf.2.2
  have hd := lower _ valid hx
  have hc : (s.filterMap p.image).length ≤ s.length := List.length_filterMap_le p.image s
  simp only [Multiset.coe_card] at hd
  omega

#print axioms transfer_lower_bound
end LeanBB
