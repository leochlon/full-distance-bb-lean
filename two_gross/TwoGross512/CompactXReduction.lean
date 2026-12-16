import TwoGross512.OwnersX.All
import TwoGross512.LocalReduction

set_option maxHeartbeats 0
namespace TwoGross512.CompactX
open LeanBB

def localRule (o : Nat) (ho : o < 144) : LocalRule 288 DataX.model.effects :=
  makeRule 288 DataX.model.effects (rawHom o) (rawRep o) (signatures.get o) (by
    have h := allOwners o ho
    simp only [ownerCheck, Bool.and_eq_true] at h
    exact h.1.1)

theorem local_related (o : Nat) (ho : o < 144) (i : Nat) (hi : i < 1584)
    (same : owner i = o) :
    signature i ∈ (localRule o ho).allowed ∧
      dataMap (model.effects i) = (localRule o ho).hom (signature i).1 ∧
      flags o (model.effects i) = (signature i).2 := by
  have large : 288 ≤ i := by
    by_contra h
    have small : i < 288 := by omega
    have hx : owner i = 144 := by simp [owner, small]
    omega
  have own : (i-288)/9 = o := by
    simpa [owner, show ¬ i < 288 by omega] using same
  have kb : (i-288)%9 < 9 := Nat.mod_lt _ (by decide)
  have eqi : 288+o*9+(i-288)%9 = i := by omega
  have hc := allOwners o ho
  simp only [ownerCheck, Bool.and_eq_true] at hc
  have hlocal := hc.1.2
  simp only [List.all_eq_true] at hlocal
  have h := hlocal ((i-288)%9) (List.mem_range.mpr kb)
  simp only [localColumnCheck, eqi, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, Prod.ext h.1.1.2 h.1.2, h.2⟩

theorem outside_all (o : Nat) (ho : o < 145) (i : Nat) (hi : i < 1584)
    (different : owner i ≠ o) : flags o (model.effects i) = 0 := by
  by_cases small : o < 144
  · have h := allOwners o small
    simp only [ownerCheck, Bool.and_eq_true] at h
    have hx := h.2
    simp only [outsideCheck, List.all_eq_true] at hx
    have hv := hx i (List.mem_range.mpr hi)
    simpa [different] using hv
  · have h : o = 144 := by omega
    subst o
    simp [flags, flagHom]

theorem singleton_related (i : Nat) (hi : i < 288) :
    dataMap (model.effects i) = DataX.model.effects i := by
  have h := singletonsVerified
  simp only [singletonCheck, List.all_eq_true] at h
  have hx := h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  exact Prod.ext hx.1.2 hx.2

theorem normal_small (i : Nat) (hi : i < 1584) (same : owner i = 144) : i < 288 := by
  unfold owner at same
  split_ifs at same with h
  · exact h
  · omega

theorem reduceBlock (o : Nat) (ho : o < 145) (s : Multiset Nat)
    (valid : Valid 1584 s) (same : ∀ i ∈ s, owner i = o)
    (quiet : flags o (effect model.effects s) = 0) :
    ∃ t, Valid 288 t ∧ effect DataX.model.effects t =
      dataMap (effect model.effects s) ∧ t.card ≤ s.card := by
  by_cases localOwner : o < 144
  · apply (localRule o localOwner).reduce_block model.effects dataMap (flags o) signature s
    · intro i hi
      exact (local_related o localOwner i (valid i hi) (same i hi)).1
    · intro i hi
      exact (local_related o localOwner i (valid i hi) (same i hi)).2.1
    · intro i hi
      exact (local_related o localOwner i (valid i hi) (same i hi)).2.2
    · exact quiet
  · have ho' : o = 144 := by omega
    subst o
    have hs : Valid 288 s := fun i hi => normal_small i (valid i hi) (same i hi)
    refine ⟨s, hs, ?_, le_rfl⟩
    exact (map_effect_eq_effect model.effects DataX.model.effects dataMap s
      (fun i hi => singleton_related i (hs i hi))).symm

theorem lower_from_data
    (dataLower : ∀ s, Valid 288 s → Failure DataX.model.effects s → 18 ≤ s.card) :
    ∀ s, Valid 1584 s → Failure model.effects s → 18 ≤ s.card := by
  intro s hv hf
  have quiet : ∀ o, o < 145 → flags o (effect model.effects s) = 0 := by
    intro o ho
    change flagHom o (effect model.effects s).1 = 0
    rw [hf.1, map_zero]
  obtain ⟨t, htv, heq, hc⟩ :=
    grouped_reduce model.effects DataX.model.effects 1584 288 145 owner dataMap flags
      owner_bound outside_all reduceBlock s hv quiet
  have failure : Failure DataX.model.effects t := by
    constructor
    · have h := congrArg Prod.fst heq
      change (effect DataX.model.effects t).1 = Nat.land (effect model.effects s).1
        22300745198530623141535718272648361505980415 at h
      rw [hf.1] at h
      exact h.trans (Nat.zero_and _)
    · have h := congrArg Prod.snd heq
      change (effect DataX.model.effects t).2 = (effect model.effects s).2 at h
      exact h.trans_ne hf.2
  exact le_trans (dataLower t htv failure) hc

#print axioms reduceBlock
#print axioms lower_from_data
end TwoGross512.CompactX
