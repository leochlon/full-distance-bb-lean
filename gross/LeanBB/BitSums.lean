
import LeanBB.Bounds

set_option maxHeartbeats 0
namespace LeanBB

def bitValue (b : Bool) : Nat := if b then 1 else 0

def planeValue : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => bitValue (Nat.testBit x i) + 2 * planeValue xs i

def addPlanes : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c == 0 then [] else [c]
  | a :: as, [], c => (a ^^^ c) :: addPlanes as [] (a &&& c)
  | [], b :: bs, c => (b ^^^ c) :: addPlanes [] bs (b &&& c)
  | a :: as, b :: bs, c =>
    (a ^^^ b ^^^ c) :: addPlanes as bs ((a &&& b) ||| ((a ^^^ b) &&& c))
termination_by a b _ => a.length + b.length

theorem addPlanes_value (a b : List Nat) (c i : Nat) :
    planeValue (addPlanes a b c) i =
      planeValue a i + planeValue b i + bitValue (Nat.testBit c i) := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil =>
      by_cases hc : c = 0
      · simp [addPlanes, hc, planeValue, bitValue]
      · simp [addPlanes, hc, planeValue]
    | cons b bs ih =>
      simp only [addPlanes, planeValue, Nat.testBit_xor, Nat.testBit_and]
      rw [ih]
      simp only [Nat.testBit_and]
      cases Nat.testBit b i <;> cases Nat.testBit c i <;> simp [bitValue, planeValue] <;> omega
  | cons a as ih =>
    cases b with
    | nil =>
      simp only [addPlanes, planeValue, Nat.testBit_xor, Nat.testBit_and]
      rw [ih]
      simp only [planeValue, Nat.testBit_and]
      cases Nat.testBit a i <;> cases Nat.testBit c i <;> simp [bitValue, planeValue] <;> omega
    | cons b bs =>
      simp only [addPlanes, planeValue, Nat.testBit_xor, Nat.testBit_and]
      rw [ih]
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
      cases Nat.testBit a i <;> cases Nat.testBit b i <;>
        cases Nat.testBit c i <;> simp [bitValue, planeValue] <;> omega

def natPlanes (mask : Nat) (n : Nat) : List Nat :=
  if n = 0 then [] else
    (if n % 2 = 1 then mask else 0) :: natPlanes mask (n / 2)
termination_by n
decreasing_by
  apply Nat.div_lt_self <;> omega

theorem natPlanes_value (mask n i : Nat) :
    planeValue (natPlanes mask n) i = if Nat.testBit mask i then n else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [natPlanes]
    by_cases hn : n = 0
    · simp [hn, planeValue]
    · rw [if_neg hn, planeValue, ih (n / 2) (Nat.div_lt_self (by omega) (by omega))]
      by_cases he : n % 2 = 1
      · simp only [he, if_true]
        cases Nat.testBit mask i <;> simp [bitValue, planeValue] <;> omega
      · simp only [he, if_false, Nat.zero_testBit, bitValue, Bool.false_eq_true, ↓reduceIte]
        cases Nat.testBit mask i <;> simp <;> omega

def weightedPlanes (masks : Nat → Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (r,w) :: ws => addPlanes (natPlanes (masks r) w) (weightedPlanes masks ws) 0

theorem weightedPlanes_value (masks : Nat → Nat) (ws : List (Nat × Nat)) (i h : Nat)
    (he : ∀ r w, (r,w) ∈ ws → Nat.testBit (masks r) i = Nat.testBit h r) :
    planeValue (weightedPlanes masks ws) i = weightValue ws h := by
  induction ws with
  | nil => rfl
  | cons rw ws ih =>
    rcases rw with ⟨r,w⟩
    simp only [weightedPlanes, addPlanes_value, natPlanes_value,
      Nat.zero_testBit, bitValue, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [he r w (by simp), ih (by intro a b hab; exact he a b (by simp [hab]))]
    rfl

def comparePlanes : List Nat → Nat → Nat → Nat × Nat
  | [], D, scopeMask => (if D = 0 then scopeMask else 0, 0)
  | b :: bs, D, scopeMask =>
    let rest := comparePlanes bs (D / 2) scopeMask
    if D % 2 = 0 then
      (rest.1 ^^^ (rest.1 &&& b), rest.2 ||| (rest.1 &&& b))
    else (rest.1 &&& b, rest.2)

theorem comparePlanes_bits (bs : List Nat) (D scopeMask i : Nat) :
    Nat.testBit (comparePlanes bs D scopeMask).1 i =
        (Nat.testBit scopeMask i && decide (planeValue bs i = D)) ∧
    Nat.testBit (comparePlanes bs D scopeMask).2 i =
        (Nat.testBit scopeMask i && decide (D < planeValue bs i)) := by
  induction bs generalizing D with
  | nil =>
    by_cases hd : D = 0
    · simp [comparePlanes, hd, planeValue]
    · simp [comparePlanes, hd, planeValue, Ne.symm hd]
  | cons b bs ih =>
    have hh := ih (D / 2)
    simp only [comparePlanes, planeValue]
    by_cases he : D % 2 = 0
    · simp only [he, if_true, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hh.1, hh.2]
      by_cases hu : Nat.testBit scopeMask i = true
      · by_cases hb : Nat.testBit b i = true
        · simp [hu, hb, bitValue]
          constructor
          · omega
          · apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            omega
        · have hb' : Nat.testBit b i = false := by cases h : Nat.testBit b i <;> simp_all
          simp [hu, hb', bitValue]
          omega
      · have hu' : Nat.testBit scopeMask i = false := by cases h : Nat.testBit scopeMask i <;> simp_all
        simp [hu']
    · simp only [he, if_false, Nat.testBit_and, hh.1, hh.2]
      by_cases hu : Nat.testBit scopeMask i = true
      · by_cases hb : Nat.testBit b i = true
        · simp [hu, hb, bitValue]
          omega
        · have hb' : Nat.testBit b i = false := by cases h : Nat.testBit b i <;> simp_all
          simp [hu, hb', bitValue]
          omega
      · have hu' : Nat.testBit scopeMask i = false := by cases h : Nat.testBit scopeMask i <;> simp_all
        simp [hu']

theorem weightedPlanes_bound (masks : Nat → Nat) (ws : List (Nat × Nat))
    (allowed D i h : Nat)
    (he : ∀ r w, (r,w) ∈ ws → Nat.testBit (masks r) i = Nat.testBit h r)
    (hi : Nat.testBit allowed i = true)
    (hz : (comparePlanes (weightedPlanes masks ws) D allowed).2 = 0) :
    weightValue ws h ≤ D := by
  have hh := (comparePlanes_bits (weightedPlanes masks ws) D allowed i).2
  rw [hz, Nat.zero_testBit, hi, Bool.true_and, weightedPlanes_value masks ws i h he] at hh
  by_contra hbad
  have hlt : D < weightValue ws h := by omega
  simp [hlt] at hh

end LeanBB
