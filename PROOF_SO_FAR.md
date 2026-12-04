# MLEST: consolidated Lean proof checkpoint

The repaired checkpoint `MLEST.ProofSoFar.model_exists` is accepted by Lean
4.36.0. See [the category-of-sets verification notes](SET_CATEGORY_VERIFICATION.md)
for the kernel checks and the unconditional graph-coded category theorem.

## Read the proof in this order

1. `MLEST/Specification.lean` — original semantic axioms and lexical formula syntax; `MLEST/CompositionArithmetic.lean` — intended additional axioms, including explicit HasZ2.
2. `FiniteUniversalSeed`, `EnlargementWithRange`, `GroundStageChain` — first stage and nested elementary stages.
3. `ReservoirHull`, `ReservoirMatching`, `GroundReservoirMatching`, `GroundMixedTable`, `GroundArrays` — countable reservoirs and reserved assignments, with incoming tables.
4. `OrderedCylinder`, `FiniteSupportShift`, `NestedLabels`, `AuxiliaryArrays` — ordered finite-support ultrapower and auxiliary structure.
5. `CountableAuxiliaryShift`, `AuxiliaryStageLaws`, `AuxiliaryAssignment`, `AuxiliaryUC` — countable reduction, extraction and unrestricted UC2.
6. `AuxiliaryInclusion`, `AuxiliaryOpenFormula`, `AuxiliaryFiniteSets` — UV2, UP2, finite sets and powersets.
7. `AuxiliarySchema`, `AuxiliaryQuery`, `AuxiliarySeparation` — formula transfer and fixed-container comprehension.
8. `AuxiliaryUniformity`, `AuxiliaryInduction` — reservation laws, adjacent Uniformity, original L1 induction and the combined intermediate theorem.
9. `ProofSoFar` — exact combined checkpoint; `AuditProofSoFar.lean` checks its type and axiom dependencies.

`ArithmeticTransport`, `MixedTable`, `NamedPreservation`, and `TwoLevelCompletion` contain additional intermediate/conditional proofs; they do not establish the final expanded model. Detailed previous progress notes are included.

## Exact scope of the checkpoint

One nonempty countable frame with first and second extensionality, second comprehension and conditional uniformity, UV2, UP2, unrestricted UC2, L1 induction, first finite sets and powersets, and fixed-container comprehension at level 2. The statement has no extra mathematical hypotheses.

Still missing: final exact composition-table transfer, PA and Z2 realization in the same frame, reification and preservation of the expanded schemes through all higher levels, and final independent syntactic consistency. HasZ2 remains an explicit target axiom. The intended upper bound is ZFC, not a proved expanded relative consistency endpoint.

## Build

Use Lean 4.36.0 and the pinned Mathlib revision in `lakefile.toml`. From the repository root:

```sh
lake exe cache get
bash scripts/check-proof-so-far.sh
```

Or run the GitHub Actions workflow **MLEST intermediate proof checkpoint**. A successful run produces `verification-checkpoint/INTERMEDIATE_PASS.txt`, only after compilation and dependency checks of the intermediate result. It does not certify five locks or seven semantic audits. The existing historical comparator evidence is for the earlier theory, not this checkpoint. The expanded final certification script remains fail-closed.

## Integrity and blockers

The original uploaded `MLEST/Specification.lean` SHA-256 is `ce344717bae23fe85614d2649d3f3324d77e9f14fb3f0fb0525198498ff4411b`. The original `frozen.sha256` instead expects `fee5211b0338ee62a7a16a2b10f2cfdabc28d6d74b440abf68451c341a6c9543`. Both original files remain unchanged. A trusted independent baseline must resolve this mismatch before final certification. The new `checkpoint-source.sha256` is a snapshot integrity manifest, not an independent frozen specification.

The local kernel checks used Lean and Mathlib v4.36.0. These checks do not resolve the historical frozen-specification mismatch.
