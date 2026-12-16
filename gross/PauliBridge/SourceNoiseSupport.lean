import PauliBridge.SourceAST
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PauliBridge.Source

/-- The exact rational value of the decimal digits retained from the source. -/
noncomputable def Decimal.value (p : Decimal) : ℝ := (p.numerator : ℝ) / (p.denominator : ℝ)

theorem Decimal.denominator_pos (p : Decimal) : 0 < p.denominator := by
  unfold Decimal.denominator
  positivity

theorem Decimal.value_bounds (p : Decimal) (h : p.validProbability = true) :
    0 < p.value ∧ p.value < 1 := by
  simp only [Decimal.validProbability, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : 0 < (p.numerator : ℝ) := by exact_mod_cast h.1.2
  have hd : 0 < (p.denominator : ℝ) := by exact_mod_cast p.denominator_pos
  have hlt : (p.numerator : ℝ) < (p.denominator : ℝ) := by exact_mod_cast h.2
  exact ⟨div_pos hn hd, (div_lt_one hd).mpr hlt⟩

/-- Both the no-fault outcome and every uniform supported alternative have
    strictly positive weight. The supported divisors are 1, 3, and 15. -/
theorem Decimal.weights_positive (p : Decimal) (h : p.validProbability = true)
    (alternatives : Nat) (ha : 0 < alternatives) :
    0 < 1 - p.value ∧ 0 < p.value / (alternatives : ℝ) := by
  have hb := p.value_bounds h
  exact ⟨sub_pos.mpr hb.2, div_pos hb.1 (by exact_mod_cast ha)⟩

def Command.noiseValid : Command → Bool
  | .xError p _ | .zError p _ | .depolarize1 p _ | .depolarize2 p _ => p.validProbability
  | _ => true

private theorem noise1_validProbability (s t : Counters) (kind : Nat)
    (p : Decimal) (qs : List Nat) (ops : List Op)
    (h : noise1 s kind p qs = some (t, ops)) : p.validProbability = true := by
  cases hp : p.validProbability with
  | false => simp [noise1, hp] at h
  | true => rfl

theorem Command.noiseValid_of_lower (c : Command) (s t : Counters) (ops : List Op)
    (h : c.lower s = some (t, ops)) : c.noiseValid = true := by
  cases c with
  | resetZ qs => rfl
  | resetX qs => rfl
  | measureZ qs => rfl
  | measureX qs => rfl
  | cx ps => rfl
  | xError p qs => exact noise1_validProbability s t 0 p qs ops h
  | zError p qs => exact noise1_validProbability s t 1 p qs ops h
  | depolarize1 p qs => exact noise1_validProbability s t 2 p qs ops h
  | depolarize2 p ps =>
      cases hp : p.validProbability with
      | false => simp [Command.lower, hp] at h
      | true => exact hp
  | detector cs rs => rfl
  | observable n rs => rfl
  | tick => rfl

theorem lowerProgram_noiseValid (cs : List Command) (s t : Counters) (ops : List Op)
    (h : lowerProgram cs s = some (t, ops)) : cs.all Command.noiseValid = true := by
  induction cs generalizing s t ops with
  | nil => rfl
  | cons c cs ih =>
      cases hc : c.lower s with
      | none => simp [lowerProgram, hc] at h
      | some head =>
          rcases head with ⟨s', head⟩
          cases ht : lowerProgram cs s' with
          | none => simp [lowerProgram, hc, ht] at h
          | some tail =>
              rcases tail with ⟨t', tail⟩
              simp only [List.all_cons, c.noiseValid_of_lower s s' head hc, ih s' t' tail ht]
              rfl

theorem noiseValid_of_mem (cs : List Command) (s t : Counters) (ops : List Op)
    (h : lowerProgram cs s = some (t, ops)) (c : Command) (hc : c ∈ cs) :
    c.noiseValid = true :=
  List.all_eq_true.mp (lowerProgram_noiseValid cs s t ops h) c hc

#print axioms Decimal.value_bounds
#print axioms Decimal.weights_positive
#print axioms Command.noiseValid_of_lower
#print axioms lowerProgram_noiseValid
#print axioms noiseValid_of_mem
end PauliBridge.Source
