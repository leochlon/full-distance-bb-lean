import PauliBridge.SourceNoiseSupport
import PauliBridge.SourceX
import PauliBridge.SourceZ

namespace PauliBridge.Source

def Command.probability : Command → Option Decimal
  | .xError p _ | .zError p _ | .depolarize1 p _ | .depolarize2 p _ => some p
  | _ => none

theorem Command.probability_valid (c : Command) (p : Decimal)
    (hc : c.noiseValid = true) (hp : c.probability = some p) :
    p.validProbability = true := by
  cases c <;> simp_all [Command.probability, Command.noiseValid]

end PauliBridge.Source

namespace PauliBridge.SourceX

theorem noise_valid : commands.all Source.Command.noiseValid = true :=
  Source.lowerProgram_noiseValid commands {} _ atoms lowered

theorem noise_weights_positive (c : Source.Command) (hc : c ∈ commands)
    (p : Source.Decimal) (hp : c.probability = some p)
    (alternatives : Nat) (ha : 0 < alternatives) :
    0 < 1 - p.value ∧ 0 < p.value / (alternatives : ℝ) :=
  p.weights_positive (c.probability_valid p (List.all_eq_true.mp noise_valid c hc) hp) alternatives ha

#print axioms noise_valid
#print axioms noise_weights_positive
end PauliBridge.SourceX

namespace PauliBridge.SourceZ

theorem noise_valid : commands.all Source.Command.noiseValid = true :=
  Source.lowerProgram_noiseValid commands {} _ atoms lowered

theorem noise_weights_positive (c : Source.Command) (hc : c ∈ commands)
    (p : Source.Decimal) (hp : c.probability = some p)
    (alternatives : Nat) (ha : 0 < alternatives) :
    0 < 1 - p.value ∧ 0 < p.value / (alternatives : ℝ) :=
  p.weights_positive (c.probability_valid p (List.all_eq_true.mp noise_valid c hc) hp) alternatives ha

#print axioms noise_valid
#print axioms noise_weights_positive
end PauliBridge.SourceZ
