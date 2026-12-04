# Ground reservoir full second-order arithmetic — uncompiled checkpoint

## Baseline and scope

This increment starts from `MLEST_Arithmetic_Seeds_UNVERIFIED.zip`. All 266 files in that archive have been preserved byte-for-byte. The newly added declarations are drafts, not checked Lean results. The corrected category-kernel baseline manifest and all incremental source manifests passed SHA-256 inspection. The pre-existing frozen specification hash discrepancy is still present and must not be bypassed for final certification. No changes were made to the frozen specification, the frozen hash, or the target `ExpandedTheory`.

## Mathematical argument

At ground stage k take the standard numeral labels N(k), the exact successor/addition/multiplication graph sets, and the empty set reserved in the elementary reservoir. Let R(k) be its actual countable family of available subsets. The reference arithmetic model has number domain Nat and set domain all subsets of N(k). The restricted arithmetic model has the SAME number domain and set domain exactly those subsets of N(k) that belong to R(k).

The two-sorted reservoir reference structure is the disjoint union of the label sort and the full subset sort. A label is detected by the diagonal of relation 3. Arithmetic number variables are restricted to labels in the reserved number set. Arithmetic set variables are restricted to subset-sort elements whose members are all in that same reserved number set. The arithmetic operations are interpreted by the reserved graph fields, using guarded first-membership Kuratowski pair and triple decoding. All lexical binders in the compiler use a fresh sum-variable name, preserving both kinds of free parameters.

Translate a whole instance of comprehension, including the existential set witness, to a first-order formula of this reservoir language. In relational syntax, the witness is bound before the distinguished number variable. The original free set variables shift by one, and the original distinguished number variable is mapped to the new number binder. Every other free number variable shifts by one. Arbitrary nested number and set quantifiers retain lexical semantics. The translated formula is true in the full reference model by unrestricted external separation on the standard number domain. Its parameters belong to the actual elementary hull. Elementarity reflects this existential assertion into the hull. The set guard ensures that the witness is a represented subset of the number domain. The same compiler identifies its defining formula with the formula evaluated with quantifiers over the restricted set sort. Thus the argument is impredicative comprehension in the restricted arithmetic model, not just arithmetical comprehension or closure under externally selected subsets.

Ground induction follows by ordinary induction over Nat for arbitrary available-set parameters; number axioms hold because the operations are the standard ones; set extensionality follows because set objects are genuine subsets of the numeral labels. The reserved empty set ensures the set sort is nonempty. These facts give Z2 on every ground reservoir.

## Lean modules and endpoints

- `MLEST/ArithmeticReservoirSyntax.lean`: guarded graph queries, fresh-variable formula compiler, correctness interface, reification of the complete comprehension instance, and general reflection through an elementary embedding.
- `MLEST/GroundArithmeticComprehension.lean`: reference and elementary-hull readings, guarded pair/triple decoding, reflection of comprehension into the actual ground hull, and `ground_hull_z2`.
- `MLEST/GroundZ2Checkpoint.lean`: `exists_z2_ground_categorical_diagram`, combining the ground Z2 assertion with the previous shifted categorical diagram.

The last endpoint asserts that the GROUND reservoirs satisfy Z2. It does **not** assert HasZ2 of the shifted MLEST frame. The standard ground arithmetic is not claimed to remain externally standard after the ultrapower. It will be necessary to enrich/reify the auxiliary stage language with the arithmetic parameters and transfer the same fixed tuple of number/operation codes and all arithmetic schema instances to the shifted lower stage, then invoke `LowerArithmetic.hasZ2` with the exact extracted data. PA on the full first-natural domain, higher-level preservation, and the final independent syntactic-consistency bridge remain outstanding.

## Verification

Three new mathematical modules, 512 lines. Static scan of their uncommented source found no `sorry`, `admit`, or `axiom` tokens. This does not constitute an axiom dependency audit. Previous 266 files unchanged; source manifests pass; `bash -n` passes for the new checkpoint script. The actual build attempt returned `lake: command not found`. No new theorem has been compiled or kernel-checked in this runtime. The new source may contain elaboration errors, including formula-realization simplification and dependent type coercions; CI must be run on the whole dependency chain. The previously supplied category-kernel evidence is the only checked baseline being relied upon. Five locks and seven semantic audits are not claimed. The original frozen specification manifest still fails on `MLEST/Specification.lean`.

To attempt the checkpoint on an environment with the pinned Lean toolchain:

```bash
lake exe cache get
bash scripts/check-ground-z2.sh
```

The dedicated GitHub workflow is `MLEST ground Z2 checkpoint`. Its PASS marker, if produced, is limited to this checkpoint and cannot certify the final expanded theory.
