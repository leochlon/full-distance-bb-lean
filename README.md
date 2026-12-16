<div align="center">

# full-distance-bb-lean

Syndrome-extraction circuits for IBM's gross and two-gross codes that keep the full code distance, proved in Lean 4.

[Gross](#gross-code-distance-12) · [Two-gross](#two-gross-code-distance-18) · [Build](#build) · [Cite](#citation)

</div>

By Hassana Labs. The circuits are at [leochl/full-distance-bb-circuits](https://huggingface.co/datasets/leochl/full-distance-bb-circuits). Every final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Gross code, distance 12

The $[[144,12,12]]$ gross code, X and Z memory over six noisy rounds. Lean reads each circuit file as bytes, parses it and runs it through its quantum semantics. No fault history on fewer than 12 locations gives a silent, nonzero-probability measurement branch with a wrong logical readout, and a 12-location one does. A two-qubit Pauli counts as one location.

```lean
theorem end_to_end_both :
    Physical.SourceDistanceExactly SourceX.inputBytes 432 ReferenceX.circuit 12 ∧
    Physical.SourceDistanceExactly SourceZ.inputBytes 432 ReferenceZ.circuit 12
```

[`gross/PauliBridge/QuantumDistanceBoth.lean`](gross/PauliBridge/QuantumDistanceBoth.lean)

The same distance for the fault models Stim exports, 44,352 columns each:

```lean
theorem exact_distance_both :
    ExactDistance grossX.model 12 ∧ ExactDistance grossZ.model 12
```

[`gross/LeanBB/GrossCertified.lean`](gross/LeanBB/GrossCertified.lean)

## Two-gross code, distance 18

The $[[288,12,18]]$ two-gross code on 576 qubits, 512 CNOT layers, 18 noisy rounds, X and Z memory. As for the gross code, Lean reads each circuit file as bytes, parses it and runs it through its quantum semantics. Each of the 1,287,936 physical alternatives of each circuit maps to exactly one column of its fault model, or to no effect, keeping its logical effect, and `frame_exact_of_projected_export` carries distance 18 to the circuit itself.

Exact distance 18 of both fault models, 268,942 (X) and 267,146 (Z) columns:

```lean
theorem exact_distance_both : ExactDistance RawX.model 18 ∧ ExactDistance RawZ.model 18
```

[`two_gross/TwoGross512/Certified.lean`](two_gross/TwoGross512/Certified.lean)

## Contents

| Folder | |
|---|---|
| `gross/LeanBB` | checker, projection, symmetry and time-lifting reductions, gross fault-model theorem |
| `gross/PauliBridge` | circuit parser, Pauli-frame interpreter, quantum semantics, end-to-end theorem |
| `two_gross/TwoGross512` | local-cost reductions, raw-model check, negative controls, two-gross theorem |
| `*/receipts` | one line per compiled module: source and object SHA-256, exit code, time, axioms |

## Build

Lean 4 v4.27.0-rc1, Mathlib `fdddb3ea`.

The certificate modules and data files are generated per circuit (0.69 GB) and are available on request. Unpack them into `gross/` and `two_gross/`, then:

```
python3 verify.py --bundles
cd gross && lake exe cache get && lake build LeanBB.GrossCertified PauliBridge.QuantumDistanceBoth
cd two_gross && lake exe cache get && lake build TwoGross512.Certified
```

Without them, `lake build $(cat LIBRARY_MODULES.txt)` in either folder builds the libraries.

## Citation

Chlon, M. and Chlon, L. *Proof-Gated Agents Discover Full-Distance Quantum Error-Correction Circuits.* Hassana Labs, 2026.

CC BY-NC 4.0.
