import LeanBB.Bounds

set_option maxHeartbeats 0
namespace LeanBB

structure SearchModel where
  n : Nat
  m : Nat
  columns : Nat → Nat × Nat
  rowMasks : Nat → Nat
  conflicts : Nat → Nat

def SearchModel.effects (m : SearchModel) : Nat → Effect := m.columns

structure SoundSearchModel (m : SearchModel) : Prop where
  rowCorrect : ∀ r, r < m.m → ∀ i, i < m.n →
    Nat.testBit (m.rowMasks r) i = Nat.testBit (m.columns i).1 r
  conflictCorrect : ∀ i, i < m.n → ∀ j, j < m.n →
    Nat.testBit (m.conflicts i) j = true →
    m.effects i + m.effects j = 0 ∨ ∃ k, k < m.n ∧ m.effects i + m.effects j = m.effects k

def removeMask (a b : Nat) : Nat := Nat.xor a (Nat.land a b)
def singleMask (i : Nat) : Nat := 2 ^ i

theorem removeMask_bit (a b i : Nat) :
    Nat.testBit (removeMask a b) i = (Nat.testBit a i && !Nat.testBit b i) := by
  unfold removeMask
  have hx : Nat.testBit (Nat.xor a (Nat.land a b)) i =
      Bool.xor (Nat.testBit a i) (Nat.testBit (Nat.land a b) i) :=
    Nat.testBit_xor a (Nat.land a b) i
  rw [hx]
  have hb : Nat.testBit (Nat.land a b) i = (Nat.testBit a i && Nat.testBit b i) :=
    Nat.testBit_and a b i
  rw [hb]
  cases Nat.testBit a i <;> cases Nat.testBit b i <;> rfl

theorem singleMask_bit (i j : Nat) :
    Nat.testBit (singleMask i) j = decide (i = j) := by
  simp [singleMask, Nat.testBit_two_pow]

def Permitted (allowed : Nat) (s : Multiset Nat) : Prop :=
  ∀ i ∈ s, Nat.testBit allowed i = true

inductive Certificate where
  | closed
  | emptyRow (row : Nat)
  | packing (rows : List Nat)
  | weighted (weights : List (Nat × Nat)) (denominator : Nat)
  | branch (column : Nat) (take skip : Certificate)
deriving Inhabited

def checkCertificate (m : SearchModel) (cert : Certificate)
    (budget : Nat) (sig : Nat × Nat) (allowed : Nat) : Bool :=
  match cert with
  | .closed => (sig.1 == 0 && sig.2 == 0) || (budget == 0 && sig.1 != 0)
  | .emptyRow r => r < m.m && Nat.testBit sig.1 r && (m.rowMasks r &&& allowed) == 0
  | .packing rs =>
      budget < rs.length &&
      rs.all (fun r => r < m.m && Nat.testBit sig.1 r) &&
      separated m.rowMasks allowed rs
  | .weighted ws D =>
      budget * D < weightValue ws sig.1 &&
      (List.range m.n).all (fun i =>
        !Nat.testBit allowed i || weightValue ws (m.columns i).1 ≤ D)
  | .branch i take skip =>
      i < m.n && 0 < budget && Nat.testBit allowed i &&
      checkCertificate m take (budget - 1)
        (Nat.xor sig.1 (m.columns i).1, Nat.xor sig.2 (m.columns i).2)
        (removeMask allowed (m.conflicts i)) &&
      checkCertificate m skip budget sig (removeMask allowed (singleMask i))

theorem emptyRow_impossible (m : SearchModel) (hm : SoundSearchModel m)
    (p s : Multiset Nat) (hmin : MinimumFailure m.effects m.n (p + s))
    (ha : Permitted allowed s) (r : Nat) (hr : r < m.m)
    (hs : Nat.testBit (effect m.effects p).1 r = true)
    (hz : m.rowMasks r &&& allowed = 0) : False := by
  have hw : ∀ i ∈ s, weightValue [(r, 1)] (m.effects i).1 ≤ 0 := by
    intro i hi
    have hin : i < m.n := hmin.valid i (Multiset.mem_add.mpr (Or.inr hi))
    have hib := ha i hi
    have hrow := hm.rowCorrect r hr i hin
    have he := congrArg (fun z => Nat.testBit z i) hz
    have hb : Nat.testBit (m.effects i).1 r = false := by
      change Nat.testBit (m.columns i).1 r = false
      dsimp only at he
      have hba : Nat.testBit (m.rowMasks r &&& allowed) i =
          (Nat.testBit (m.rowMasks r) i && Nat.testBit allowed i) := Nat.testBit_and _ _ _
      rw [hba] at he
      simp only [hrow, hib, Bool.and_true, Nat.zero_testBit] at he
      exact he
    simp [weightValue, hb]
  have hbound := weightValue_effect_le m.effects [(r, 1)] s 0 hw
  rw [failure_remainder_effect hmin.failure] at hbound
  simp [weightValue, hs] at hbound

theorem packing_impossible (m : SearchModel) (hm : SoundSearchModel m)
    (p s : Multiset Nat) (hmin : MinimumFailure m.effects m.n (p + s))
    (ha : Permitted allowed s) (rs : List Nat)
    (hrows : ∀ r ∈ rs, r < m.m ∧ Nat.testBit (effect m.effects p).1 r = true)
    (hsep : separated m.rowMasks allowed rs = true)
    (hcard : s.card < rs.length) : False := by
  have hw : ∀ i ∈ s, weightValue (rs.map (fun r => (r, 1))) (m.effects i).1 ≤ 1 := by
    intro i hi
    rw [← countRows_weight]
    apply countRows_le_one
    apply List.Pairwise.imp_of_mem _ (separated_sound m.rowMasks allowed rs hsep)
    intro a b ha' hb' hab
    have hin : i < m.n := hmin.valid i (Multiset.mem_add.mpr (Or.inr hi))
    have hx := disjoint_testBits hab (ha i hi)
    have hma := hm.rowCorrect a (hrows a ha').1 i hin
    have hmb := hm.rowCorrect b (hrows b hb').1 i hin
    simpa only [hma, hmb] using hx
  have hbound := weightValue_effect_le m.effects (rs.map (fun r => (r, 1))) s 1 hw
  rw [failure_remainder_effect hmin.failure, ← countRows_weight] at hbound
  rw [countRows_eq_length rs _ (fun r hr => (hrows r hr).2)] at hbound
  simp only [Nat.mul_one] at hbound
  omega

theorem pair_le_prefix {p s : Multiset Nat} {i j : Nat} (hj : j ∈ s) :
    i ::ₘ j ::ₘ 0 ≤ p + (i ::ₘ s) := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hj
  apply Multiset.le_iff_exists_add.mpr
  refine ⟨p + r, ?_⟩
  simp only [Multiset.cons_add, Multiset.add_cons, zero_add]

theorem checkCertificate_sound (m : SearchModel) (hm : SoundSearchModel m)
    (cert : Certificate) (budget : Nat) (p s : Multiset Nat) (allowed : Nat)
    (hcheck : checkCertificate m cert budget (effect m.effects p) allowed = true)
    (hmin : MinimumFailure m.effects m.n (p + s))
    (hp : p ≠ 0) (ha : Permitted allowed s) (hb : s.card ≤ budget) : False := by
  induction cert generalizing budget p s allowed with
  | closed =>
    simp only [checkCertificate, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne] at hcheck
    rcases hcheck with ⟨hh, hl⟩ | ⟨hbudget, hh⟩
    · exact minimum_no_zero_subsum hmin (Multiset.le_iff_exists_add.mpr ⟨s, rfl⟩) hp (Prod.ext hh hl)
    · have hs : s = 0 := Multiset.card_eq_zero.mp (by omega)
      have hz := hmin.failure.1
      simp only [hs, add_zero] at hz
      exact hh hz
  | emptyRow r =>
    simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    exact emptyRow_impossible m hm p s hmin ha r hcheck.1.1 hcheck.1.2 hcheck.2
  | packing rs =>
    simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hcheck
    exact packing_impossible m hm p s hmin ha rs hcheck.1.2 hcheck.2 (by omega)
  | weighted ws D =>
    simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hcheck
    have hw : ∀ i ∈ s, weightValue ws (m.effects i).1 ≤ D := by
      intro i hi
      have hin := hmin.valid i (Multiset.mem_add.mpr (Or.inr hi))
      have hv := hcheck.2 i (List.mem_range.mpr hin)
      simpa [ha i hi, SearchModel.effects] using hv
    have hx := weightValue_effect_le m.effects ws s D hw
    rw [failure_remainder_effect hmin.failure] at hx
    have hc := Nat.mul_le_mul_right D hb
    omega
  | branch i take skip iht ihs =>
    simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hin, hbudget⟩, hallow⟩, htake⟩, hskip⟩
    by_cases hi : i ∈ s
    · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hi
      have hmin' : MinimumFailure m.effects m.n ((i ::ₘ p) + s') := by
        simpa only [Multiset.cons_add, Multiset.add_cons] using hmin
      have hpermitted : Permitted (removeMask allowed (m.conflicts i)) s' := by
        intro j hj
        have hjin := hmin.valid j (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hj)))
        have hja := ha j (Multiset.mem_cons_of_mem hj)
        have hno : Nat.testBit (m.conflicts i) j = false := by
          by_contra hh
          have hy : Nat.testBit (m.conflicts i) j = true := by
            cases he : Nat.testBit (m.conflicts i) j <;> simp_all
          exact minimum_no_pair hmin i j (pair_le_prefix hj)
            (hm.conflictCorrect i hin j hjin hy)
        simp [removeMask_bit, hja, hno]
      have htake' : checkCertificate m take (budget - 1) (effect m.effects (i ::ₘ p))
          (removeMask allowed (m.conflicts i)) = true := by
        have hsig : effect m.effects (i ::ₘ p) =
            (Nat.xor (effect m.effects p).1 (m.columns i).1,
             Nat.xor (effect m.effects p).2 (m.columns i).2) := by
          rw [effect_cons]
          apply Prod.ext
          · exact Nat.xor_comm _ _
          · exact Nat.xor_comm _ _
        rw [hsig]
        exact htake
      apply iht (budget - 1) (i ::ₘ p) s' _ htake' hmin' (by simp) hpermitted
      simpa using (show s'.card ≤ budget - 1 by simpa using Nat.le_sub_one_of_lt (by simpa using hb))
    · have hpermitted : Permitted (removeMask allowed (singleMask i)) s := by
        intro j hj
        have hne : i ≠ j := by intro h; subst j; exact hi hj
        simp [removeMask_bit, singleMask_bit, ha j hj, hne]
      exact ihs budget p s _ hskip hmin hp hpermitted hb

def indexMask : List Nat → Nat
  | [] => 0
  | i :: is => Nat.lor (singleMask i) (indexMask is)

theorem indexMask_bit (is : List Nat) (j : Nat) :
    Nat.testBit (indexMask is) j = decide (j ∈ is) := by
  induction is with
  | nil => simp [indexMask]
  | cons i is ih =>
    simp only [indexMask]
    have ho : Nat.testBit (Nat.lor (singleMask i) (indexMask is)) j =
        (Nat.testBit (singleMask i) j || Nat.testBit (indexMask is) j) := Nat.testBit_or _ _ _
    rw [ho, singleMask_bit, ih]
    simp [List.mem_cons, eq_comm]

def initialAllowed (m : SearchModel) (i : Nat) : Nat :=
  removeMask (indexMask ((List.range m.n).filter (fun j => i < j))) (m.conflicts i)

theorem initialAllowed_bit (m : SearchModel) (i j : Nat) :
    Nat.testBit (initialAllowed m i) j =
      (decide (j < m.n ∧ i < j) && !Nat.testBit (m.conflicts i) j) := by
  simp [initialAllowed, removeMask_bit, indexMask_bit, List.mem_filter, List.mem_range]

end LeanBB
