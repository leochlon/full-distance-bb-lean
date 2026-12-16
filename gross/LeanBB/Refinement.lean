import LeanBB.LiftChecker
set_option maxHeartbeats 0
namespace LeanBB

theorem filterMap_all_some (f : Nat → Option Nat) (xs : List Nat)
    (hlen : (xs.filterMap f).length = xs.length) :
    ∀ i ∈ xs, ∃ j, f i = some j := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases he : f i with
    | none =>
      have hb := List.length_filterMap_le f xs
      simp only [List.filterMap_cons,he,List.length_cons] at hlen
      omega
    | some j =>
      have ht : (xs.filterMap f).length = xs.length := by
        simpa only [List.filterMap_cons,he,List.length_cons,Nat.add_right_cancel_iff] using hlen
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨j,he⟩
      · exact ih ht k hk

theorem filterMap_eq_map_class (f : Nat → Option Nat) (cls : Nat → Nat) (xs : List Nat)
    (h : ∀ i ∈ xs, f i = some (cls i)) : xs.filterMap f = xs.map cls := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := h i (by simp)
    have hs := ih (fun j hj => h j (by simp [hj]))
    simp only [List.filterMap_cons,hi,List.map_cons,hs]

theorem refinement_lower_bound (m : FaultModel) (n : Nat) (target : Nat → Effect)
    (p : ColumnProjection m.faultCount n m.effects target)
    (cls : Nat → Nat) (choices : Nat → List Nat)
    (class_of_some : ∀ i, i < m.faultCount → ∀ c, p.image i = some c → cls i = c)
    (choice_of_some : ∀ i, i < m.faultCount → ∀ c, p.image i = some c → i ∈ choices c)
    (patterns : Nat → List Nat) (count : Nat)
    (lower : ∀ s, Valid n s → Failure target s → 11 ≤ s.card)
    (enumeration : ∀ s, Valid n s → Failure target s → s.card ≤ 11 →
      ∃ k, k < count ∧ s = (patterns k : Multiset Nat))
    (no_lift : ∀ k, k < count → ∀ s : Multiset Nat, Valid m.faultCount s →
      s.map cls = (patterns k : Multiset Nat) →
      (∀ i ∈ s, i ∈ choices (cls i)) → (effect m.effects s).1 ≠ 0) :
    DistanceAtLeast m 12 := by
  intro xs hf
  by_contra hbad
  have hlen : xs.length ≤ 11 := by omega
  have hv := projection_valid p xs hf.1
  have pe := projection_effect p xs hf.1
  have hfull := totalEffect_eq_effect m xs
  have hx : Failure target (xs.filterMap p.image : Multiset Nat) := by
    constructor
    · have he := congrArg Prod.fst pe
      simpa only [effectHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        ← hfull,hf.2.1,map_zero] using he
    · have he := congrArg Prod.snd pe
      change (effect target ↑(xs.filterMap p.image)).2 = (effect m.effects ↑xs).2 at he
      rw [← hfull] at he
      exact he.trans_ne hf.2.2
  have hd := lower _ hv hx
  have hb := List.length_filterMap_le p.image xs
  have heq : (xs.filterMap p.image).length = xs.length := by
    simp only [Multiset.coe_card] at hd
    omega
  have hall := filterMap_all_some p.image xs heq
  have hsomes : ∀ i ∈ xs, p.image i = some (cls i) := by
    intro i hi
    obtain ⟨c,hc⟩ := hall i hi
    have hh := class_of_some i (hf.1 i hi) c hc
    simpa only [hh] using hc
  have hmap := filterMap_eq_map_class p.image cls xs hsomes
  have hsmall : (xs.filterMap p.image : Multiset Nat).card ≤ 11 := by
    simpa only [Multiset.coe_card] using le_trans hb hlen
  obtain ⟨k,hk,hpat⟩ := enumeration _ hv hx hsmall
  have hclasses : (xs : Multiset Nat).map cls = (patterns k : Multiset Nat) := by
    change (xs.map cls : Multiset Nat) = (patterns k : Multiset Nat)
    rw [← hmap]
    exact hpat
  have hchoices : ∀ i ∈ (xs : Multiset Nat), i ∈ choices (cls i) := by
    intro i hi
    exact choice_of_some i (hf.1 i hi) (cls i) (hsomes i hi)
  have hno := no_lift k hk (xs : Multiset Nat) hf.1 hclasses hchoices
  apply hno
  rw [← totalEffect_eq_effect m xs]
  exact hf.2.1

theorem model_lower_multiset (m : FaultModel) (d : Nat) (lower : DistanceAtLeast m d) :
    ∀ s, Valid m.faultCount s → Failure m.effects s → d ≤ s.card := by
  classical
  intro s hv hf
  have hs : (s.toList : Multiset Nat) = s := Multiset.coe_toList s
  have hvalid : ValidFaults m s.toList := by
    intro i hi
    have hi' : i ∈ (s.toList : Multiset Nat) := hi
    rw [hs] at hi'
    exact hv i hi' 
  have hfailure : UndetectedLogicalFailure m s.toList := by
    refine ⟨hvalid,?_⟩
    rw [totalEffect_eq_effect m s.toList,hs]
    exact hf
  have hd := lower s.toList hfailure
  simpa only [Multiset.length_toList] using hd

theorem transfer_model_lower_bound (src dst : FaultModel) (d : Nat)
    (p : ColumnProjection src.faultCount dst.faultCount src.effects dst.effects)
    (lower : DistanceAtLeast dst d) : DistanceAtLeast src d :=
  transfer_lower_bound src dst.effects dst.faultCount d p (model_lower_multiset dst d lower)

#print axioms refinement_lower_bound
#print axioms transfer_model_lower_bound
end LeanBB
