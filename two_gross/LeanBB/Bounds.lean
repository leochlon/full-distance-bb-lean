import LeanBB.XorSpace

set_option maxHeartbeats 0
namespace LeanBB

def weightValue : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (r, w) :: ws, h => (if Nat.testBit h r then w else 0) + weightValue ws h

@[simp] theorem weightValue_zero (ws : List (Nat × Nat)) : weightValue ws 0 = 0 := by
  induction ws with
  | nil => rfl
  | cons rw ws ih => simp [weightValue, ih]

theorem weightValue_xor_le (ws : List (Nat × Nat)) (a b : Nat) :
    weightValue ws (Nat.xor a b) ≤ weightValue ws a + weightValue ws b := by
  induction ws with
  | nil => simp [weightValue]
  | cons rw ws ih =>
    rcases rw with ⟨r, w⟩
    change (if Nat.testBit (Nat.xor a b) r then w else 0) + weightValue ws (Nat.xor a b) ≤
      ((if Nat.testBit a r then w else 0) + weightValue ws a) +
      ((if Nat.testBit b r then w else 0) + weightValue ws b)
    have hx : Nat.testBit (Nat.xor a b) r = Bool.xor (Nat.testBit a r) (Nat.testBit b r) :=
      Nat.testBit_xor a b r
    rw [hx]
    cases Nat.testBit a r <;> cases Nat.testBit b r <;> simp_all <;> omega

theorem weightValue_effect_le (c : Nat → Effect) (ws : List (Nat × Nat))
    (s : Multiset Nat) (D : Nat) (h : ∀ i ∈ s, weightValue ws (c i).1 ≤ D) :
    weightValue ws (effect c s).1 ≤ s.card * D := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have hi := h i (by simp)
    have hs := ih (fun j hj => h j (by simp [hj]))
    calc
      weightValue ws (effect c (i ::ₘ s)).1 =
          weightValue ws (Nat.xor (c i).1 (effect c s).1) := by
          simp only [effect_cons, Prod.fst_add, xorNat_add]
      _ ≤ weightValue ws (c i).1 + weightValue ws (effect c s).1 :=
          weightValue_xor_le ws _ _
      _ ≤ D + s.card * D := Nat.add_le_add hi hs
      _ = (i ::ₘ s).card * D := by simp [Nat.succ_mul, Nat.add_comm]

def countRows : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, h => (if Nat.testBit h r then 1 else 0) + countRows rs h

theorem countRows_weight (rs : List Nat) (h : Nat) :
    countRows rs h = weightValue (rs.map (fun r => (r, 1))) h := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [countRows, List.map_cons, weightValue, ih]

theorem countRows_eq_zero (rs : List Nat) (h : Nat)
    (hh : ∀ r ∈ rs, Nat.testBit h r = false) : countRows rs h = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hh r (by simp)
    have hs := ih (fun q hq => hh q (by simp [hq]))
    simp [countRows, hr, hs]

theorem countRows_eq_length (rs : List Nat) (h : Nat)
    (hh : ∀ r ∈ rs, Nat.testBit h r = true) : countRows rs h = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hh r (by simp)
    have hs := ih (fun q hq => hh q (by simp [hq]))
    simp [countRows, hr, hs, Nat.add_comm]

theorem countRows_le_one (rs : List Nat) (h : Nat)
    (hh : rs.Pairwise (fun r q => ¬ (Nat.testBit h r = true ∧ Nat.testBit h q = true))) :
    countRows rs h ≤ 1 := by
  induction rs with
  | nil => simp [countRows]
  | cons r rs ih =>
    rcases List.pairwise_cons.mp hh with ⟨hr, hs⟩
    cases hb : Nat.testBit h r with
    | false => simpa [countRows, hb] using ih hs
    | true =>
      have hz : countRows rs h = 0 := countRows_eq_zero rs h (by
        intro q hq
        have hn := hr q hq
        cases he : Nat.testBit h q <;> simp_all)
      simp [countRows, hb, hz]

def separated (masks : Nat → Nat) (allowed : Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
      rs.all (fun q => (masks r &&& masks q &&& allowed) == 0) &&
      separated masks allowed rs

theorem separated_sound (masks : Nat → Nat) (allowed : Nat) (rs : List Nat)
    (h : separated masks allowed rs = true) :
    rs.Pairwise (fun r q => (masks r &&& masks q &&& allowed) = 0) := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    simp only [separated, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

theorem disjoint_testBits {a b allowed i : Nat}
    (h : a &&& b &&& allowed = 0) (hi : Nat.testBit allowed i = true) :
    ¬ (Nat.testBit a i = true ∧ Nat.testBit b i = true) := by
  intro hab
  have he := congrArg (fun v => Nat.testBit v i) h
  simp [Nat.testBit_and, hi, hab.1, hab.2] at he

theorem separated_column_bound (c : Nat → Effect) (masks : Nat → Nat)
    (allowed : Nat) (rs : List Nat) (i : Nat)
    (hm : ∀ r, Nat.testBit (masks r) i = Nat.testBit (c i).1 r)
    (ha : Nat.testBit allowed i = true)
    (hs : separated masks allowed rs = true) :
    countRows rs (c i).1 ≤ 1 := by
  apply countRows_le_one
  apply List.Pairwise.imp _ (separated_sound masks allowed rs hs)
  intro a b hab
  have hx := disjoint_testBits hab ha
  simpa only [hm] using hx

end LeanBB
