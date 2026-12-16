import PauliBridge.PhysicalDistance
import PauliBridge.SourceNoiseSupport
import PauliBridge.SourceBytes

namespace PauliBridge.Physical
noncomputable section

/-- An explicit source-to-quantum distance certificate. The literal source
    bytes bind all reset/measurement bases and decimal noise probabilities.
    `wires` is the source wire bound; the quantum register may include unused
    spectator wires. The source renderer supplies the final line terminator
    omitted by these frozen files. -/
def SourceDistanceExactly {n : Nat} (input : Source.Bytes) (wires : Nat)
    (ops : List (Coupling.Op n)) (d : Nat) : Prop :=
  ∃ (commands : List Source.Command) (atoms : List Source.Op) (counters : Source.Counters),
    Source.programBytes commands = input ++ [10] ∧
    Source.lowerProgram commands {} = some (counters, atoms) ∧
    ops.map Coupling.Op.erase = atoms ∧
    atoms.all (Source.Op.wireValid wires) = true ∧
    commands.all Source.Command.noiseValid = true ∧
    DistanceExactly ops (PhysicalSupport.zeroState n) d

end
end PauliBridge.Physical
