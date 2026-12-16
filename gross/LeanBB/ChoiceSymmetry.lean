import LeanBB.Morphisms
set_option maxHeartbeats 0
namespace LeanBB

structure ChoiceMap (n : Nat) (source : Nat → Effect) (cls : Nat → Nat)
    (choices : Nat → List Nat) where
  index : Nat → Nat
  onClass : Nat → Nat
  detector : XorNat →+ XorNat
  valid : ∀ i, i < n → index i < n
  detectorCorrect : ∀ i, i < n → (source (index i)).1 = detector (source i).1
  classCorrect : ∀ i, i < n → cls (index i) = onClass (cls i)
  choiceCorrect : ∀ i, i < n → i ∈ choices (cls i) → index i ∈ choices (cls (index i))

theorem ChoiceMap.valid_map {n : Nat} {source : Nat → Effect} {cls : Nat → Nat}
    {choices : Nat → List Nat} (g : ChoiceMap n source cls choices)
    {s : Multiset Nat} (hv : Valid n s) : Valid n (s.map g.index) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
  exact g.valid i (hv i hi)

theorem ChoiceMap.choices_map {n : Nat} {source : Nat → Effect} {cls : Nat → Nat}
    {choices : Nat → List Nat} (g : ChoiceMap n source cls choices)
    {s : Multiset Nat} (hv : Valid n s) (hc : ∀ i ∈ s, i ∈ choices (cls i)) :
    ∀ j ∈ s.map g.index, j ∈ choices (cls j) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
  exact g.choiceCorrect i (hv i hi) (hc i hi)

theorem ChoiceMap.classes_map {n : Nat} {source : Nat → Effect} {cls : Nat → Nat}
    {choices : Nat → List Nat} (g : ChoiceMap n source cls choices)
    (s : Multiset Nat) (hv : Valid n s) :
    (s.map g.index).map cls = (s.map cls).map g.onClass := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | @cons i s ih =>
    have hi := g.classCorrect i (hv i (by simp))
    have hs := ih (fun j hj => hv j (by simp [hj]))
    simp only [Multiset.map_cons]
    rw [hi,hs]

theorem ChoiceMap.detector_effect {n : Nat} {source : Nat → Effect} {cls : Nat → Nat}
    {choices : Nat → List Nat} (g : ChoiceMap n source cls choices)
    (s : Multiset Nat) (hv : Valid n s) :
    (effect source (s.map g.index)).1 = g.detector (effect source s).1 := by
  induction s using Multiset.induction_on with
  | empty => simpa using (map_zero g.detector).symm
  | @cons i s ih =>
    have hi := g.detectorCorrect i (hv i (by simp))
    have hs := ih (fun j hj => hv j (by simp [hj]))
    simp only [Multiset.map_cons,effect_cons,Prod.fst_add]
    rw [hi,hs]
    exact (g.detector.map_add _ _).symm

theorem ChoiceMap.pullback {n : Nat} {source : Nat → Effect} {cls : Nat → Nat}
    {choices : Nat → List Nat} (g : ChoiceMap n source cls choices)
    (p q : Multiset Nat) (hpq : p.map g.onClass = q)
    (no_q : ∀ s, Valid n s → s.map cls = q →
      (∀ i ∈ s, i ∈ choices (cls i)) → (effect source s).1 ≠ 0) :
    ∀ s, Valid n s → s.map cls = p →
      (∀ i ∈ s, i ∈ choices (cls i)) → (effect source s).1 ≠ 0 := by
  intro s hv hcls hchoices hzero
  have hclass : (s.map g.index).map cls = q := by
    rw [g.classes_map s hv,hcls,hpq]
  have hh := no_q (s.map g.index) (g.valid_map hv) hclass (g.choices_map hv hchoices)
  apply hh
  rw [g.detector_effect s hv,hzero,map_zero]

#print axioms ChoiceMap.pullback
end LeanBB
