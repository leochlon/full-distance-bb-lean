
import LeanBB.Projection
set_option maxHeartbeats 0
namespace LeanBB

def shiftLeftHom (k : Nat) : XorNat →+ XorNat where
  toFun := fun a => Nat.shiftLeft a k
  map_zero' := by simp
  map_add' := by intro a b; exact Nat.shiftLeft_xor_distrib

def pairPackHom (k : Nat) : Effect →+ XorNat :=
  AddMonoidHom.fst XorNat XorNat +
    (shiftLeftHom k).comp (AddMonoidHom.snd XorNat XorNat)

def parityHom (bits : Nat) : XorNat →+ XorNat :=
  (maskHom 1).comp ((List.range bits).foldl
    (fun acc k => ((AddMonoidHom.id XorNat) + shiftRightHom (2^k)).comp acc)
    (AddMonoidHom.id XorNat))

def linearMasksHom (bits : Nat) (rows : List Nat) : XorNat →+ XorNat :=
  rows.zipIdx.foldl
    (fun acc p => acc + (shiftLeftHom p.2).comp ((parityHom bits).comp (maskHom p.1))) 0

structure FailureMap (m : SearchModel) where
  index : Nat → Nat
  detector : XorNat →+ XorNat
  recover : Effect →+ XorNat
  valid : ∀ i, i < m.n → index i < m.n
  related : ∀ i, i < m.n →
    (m.effects (index i)).1 = detector (m.effects i).1 ∧
    (m.effects i).2 = recover ((m.effects i).1, (m.effects (index i)).2)

theorem FailureMap.valid_map {m : SearchModel} (f : FailureMap m)
    {s : Multiset Nat} (hv : Valid m.n s) : Valid m.n (s.map f.index) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hj
  exact f.valid i (hv i hi)

theorem FailureMap.detector_effect {m : SearchModel} (f : FailureMap m)
    (s : Multiset Nat) (hv : Valid m.n s) :
    (effect m.effects (s.map f.index)).1 = f.detector (effect m.effects s).1 := by
  induction s using Multiset.induction_on with
  | empty => simpa using (map_zero f.detector).symm
  | @cons i s ih =>
    have hh := (f.related i (hv i (by simp))).1
    have hs := ih (fun j hj => hv j (by simp [hj]))
    simp only [Multiset.map_cons, effect_cons, Prod.fst_add]
    rw [hh,hs]
    exact (f.detector.map_add _ _).symm

theorem FailureMap.recover_effect {m : SearchModel} (f : FailureMap m)
    (s : Multiset Nat) (hv : Valid m.n s) :
    (effect m.effects s).2 =
      f.recover ((effect m.effects s).1, (effect m.effects (s.map f.index)).2) := by
  induction s using Multiset.induction_on with
  | empty =>
    change (0 : XorNat) = f.recover 0
    exact (map_zero f.recover).symm
  | @cons i s ih =>
    have hh := (f.related i (hv i (by simp))).2
    have hs := ih (fun j hj => hv j (by simp [hj]))
    simp only [Multiset.map_cons, effect_cons, Prod.fst_add, Prod.snd_add]
    rw [hh,hs]
    exact (f.recover.map_add
      ((m.effects i).1, (m.effects (f.index i)).2)
      ((effect m.effects s).1, (effect m.effects (s.map f.index)).2)).symm

theorem FailureMap.failure_map {m : SearchModel} (f : FailureMap m)
    {s : Multiset Nat} (hv : Valid m.n s) (hf : Failure m.effects s) :
    Failure m.effects (s.map f.index) := by
  constructor
  · rw [f.detector_effect s hv, hf.1, map_zero]
  · intro hz
    have hh := f.recover_effect s hv
    rw [hf.1,hz] at hh
    change (effect m.effects s).2 = f.recover 0 at hh
    rw [map_zero] at hh
    exact hf.2 hh

def act (generators : Bool → Nat → Nat) : List Bool → Nat → Nat
  | [], i => i
  | b :: bs, i => act generators bs (generators b i)

theorem act_valid {m : SearchModel} (g : Bool → FailureMap m) (word : List Bool)
    (i : Nat) (hi : i < m.n) : act (fun b => (g b).index) word i < m.n := by
  induction word generalizing i with
  | nil => exact hi
  | cons b bs ih => exact ih _ ((g b).valid i hi)

theorem act_failure {m : SearchModel} (g : Bool → FailureMap m) (word : List Bool)
    (s : Multiset Nat) (hv : Valid m.n s) (hf : Failure m.effects s) :
    Failure m.effects (s.map (act (fun b => (g b).index) word)) := by
  induction word generalizing s with
  | nil => simpa [act] using hf
  | cons b bs ih =>
    have hh := ih (s.map (g b).index) ((g b).valid_map hv) ((g b).failure_map hv hf)
    simpa only [Multiset.map_map, Function.comp_def, act] using hh

theorem act_minimum {m : SearchModel} (g : Bool → FailureMap m) (word : List Bool)
    (s : Multiset Nat) (hm : MinimumFailure m.effects m.n s) :
    MinimumFailure m.effects m.n (s.map (act (fun b => (g b).index) word)) where
  valid := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
    exact act_valid g word i (hm.valid i hi)
  failure := act_failure g word s hm.valid hm.failure
  minimal := by
    intro u hu hc
    apply hm.minimal u hu
    simpa only [Multiset.card_map] using hc

theorem act_rank {m : SearchModel} (g : Bool → FailureMap m) (rank : Nat → Nat)
    (hr : ∀ b i, i < m.n → rank ((g b).index i) = rank i)
    (word : List Bool) (i : Nat) (hi : i < m.n) :
    rank (act (fun b => (g b).index) word i) = rank i := by
  induction word generalizing i with
  | nil => rfl
  | cons b bs ih =>
    exact (ih _ ((g b).valid i hi)).trans (hr b i hi)

#print axioms act_minimum
end LeanBB
