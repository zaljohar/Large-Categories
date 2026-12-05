# MRPPT: additive source completion attempt

## Provenance and status
This archive starts from `MLEST_MRPPT_verified_checkpoint.zip`. Every file in that checkpoint, including all checked source and old verification evidence, is preserved byte-for-byte. The new files are additive. In particular the verified core endpoint `MLEST.MRPPT.expanded_model_with_mrppt_core` is unchanged.

The new source attempts the combined endpoint `MLEST.MRPPT.expanded_model_with_mrppt` in `MLEST/MRPPT/Full.lean`. Its statement is explicit in `FullSpecification.lean`; it requires the original ExpandedTheory and both original internal category conclusions on the same model, and `HasMRPPT`. The latter contains the existing graded core plus the component laws for every coded site. It is not a rename of the old core.

**New source is uncompiled.** This environment has no Lean, Lake or Elan executable; network access to retrieve the pinned toolchain failed. No new kernel, comparator or replay success is claimed. The old checkpoint evidence applies only to its original endpoint and checked leaf modules. The new `FullSpecification`/`Full` are candidate statements and proofs, not a verified completion.

## Added modules
- `ExactCompletion`: represented inverse, disjointness of coproduct injections, canonical stable-coproduct comparison, effective quotient packaging.
- `MixedStageRepresentation`: bounds for stages/transitions when the input definitions lie above the stage index.
- `CofinalStages`: actual stage objects and represented transition maps, common input bounds and cofinal representatives.
- `FiniteLanguage`: formula splicing checked using the frozen syntax and unary renaming theorem, fixed-language presheaves and maps, closure of basic categorical constructions and logical operations, faithful raising, equivalence with finite representation.
- `NaturalityCompletion`: simultaneous parameter/input/output reindexing for exponential and power representatives, slice reindexing, common-stage uniqueness, action identity and composition.
- `StageUniversal`: actual exponential evaluation, power membership predicate, slice projection/evaluation, and truth classifier pullback.
- `FullSpecification`, `Full`: the combined explicit component statement and proof assembly.

## Compilation order and audit
Run from the repository root with the pinned Lean 4.36.0 toolchain and the existing Mathlib manifest:

```bash
bash scripts/check-mrppt-completion.sh
```

For debugging the new source, first compile these modules in order (the old dependencies are unchanged):

```bash
lake build MLEST.MRPPT.ExactCompletion
lake build MLEST.MRPPT.MixedStageRepresentation
lake build MLEST.MRPPT.CofinalStages
lake build MLEST.MRPPT.FiniteLanguage
lake build MLEST.MRPPT.NaturalityCompletion
lake build MLEST.MRPPT.StageUniversal
lake build MLEST.MRPPT.FullSpecification
lake build MLEST.MRPPT.Full
```

After successful compilation, run `bash scripts/check-mrppt-completion.sh --replay` in the environment that has the external checkers and sandbox installed. This runs the trust-zero inventory, paranoid replay, four external replays and full Comparator. Inspect the raw outputs, including NanoDa's error counters, before recording any verdict. The separate reference fixture uses the same explicit specification and helper library; it does not import `Full`, but it duplicates the assembly proof and is not independently authored semantic certification. Do not conflate it with the independent mathematical specification audit.

## Scope of remaining checking
1. Elaborate and kernel-check all added proofs. Particular high-risk areas are the new `fo_splice` tactic, its level-bound simplification, proof-dependent stage definitions and long explicit endpoint assembly. Preserve the exact mathematical statements; repair proof scripts without new axioms or weakened claims.
2. Audit the fixed-language categories: the source now states closure for the defining relations of the principal finite constructions and mediators. The complete finite-level categorical universal-property packages and the sharp one-language-step quotient bound have not been separately formalized as such. Verify/complete these if required for the original full mathematical specification.
3. Audit the naturality equations against the original direct-limit equivalences: source proves reindexing of representative readouts and their identity/composition laws. Explicit quotient-level natural transformations and all categorical naturality squares (especially dependent-slice evaluation and parameter changes) still need a final semantic coverage review and, if necessary, additional Lean lemmas. The combined endpoint is explicit about its actual clauses.
4. The hierarchy is external, with finite-level representations on one fixed carrier. Do not replace graded universal properties with ordinary Cartesian closedness, and do not assert existence of a single internal code for the infinite hierarchy.
5. Execute the seven semantic audits against the original mathematical target, not merely the compiled declarations; no new semantic PASS has been recorded in this archive.

No new set-theoretic axioms, `sorry`, `admit` or artificial universe enlargement have been introduced in the added source. Old handoff and coverage files are historical checkpoint records, not instructions to redo the verified core.
