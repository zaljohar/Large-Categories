# First PA seed checkpoint — UNVERIFIED

## Scope

This checkpoint continues the Arithmetic Graph Extraction edition, without modifying any of its files. It retains `HasZ2` as an explicit target axiom and the exact existing `HasFirstPA`, `FirstSum`, `FirstProduct`, and `FirstBijection` definitions. It does not assert that `HasFirstPA` has already been transferred to the shifted model.

## Mathematical argument

A graph satisfying `FirstBijection m g P Q` gives an equivalence between the subtypes `{x // P x}` and `{y // Q y}` by choosing the unique output for each input. In the reverse direction, if the input subtype is finite, enumerate it and form the finite list of Kuratowski pair codes for the given equivalence. `FirstFiniteSets` supplies a first-level graph representative. Pair-coordinate uniqueness and exact graph membership prove the three clauses of `FirstBijection`, including no extraneous entries. This is not unrestricted first-level comprehension.

For a standard numeral label `N.label n`, its first-member subtype is equivalent to `Fin n`. The tagged disjoint union in `FirstSum` is equivalent to `Fin a ⊕ Fin b`; the two tag labels are distinct by numeral injectivity. The target of `FirstProduct` is equivalent to `Fin a × Fin b`. Pair-code existence and uniqueness make the equivalences exact. Finite cardinality therefore gives `FirstSum (label a) (label b) (label c) ↔ a+b=c` and `FirstProduct (label a) (label b) (label c) ↔ a*b=c`. The converse directions produce represented graphs by the preceding finite-graph lemma.

Only at the finite/universal seed, where `nat_complete` proves every `NatObj` is a standard numeral, use the equivalence from `Nat` to the entire `FirstNumSort`. Transport the ordinary successor, addition and multiplication functions to that sort. Their exact first-language graph laws follow from the cardinal calculations and first extensionality. The existing arithmetic isomorphism machinery transports the seven `ArithBase` clauses and the induction scheme (the set sort is the dummy `Unit` sort of the existing `HasFirstPA` specification). Induction here follows from metatheoretic natural-number induction on the standard seed; the later nonstandard stages require elementary transfer instead.

The seed constructor is repeated with the new proven property, and the original recursive ground-array constructor is applied with the original arithmetic reservations. No extra condition is imposed on its reservoir or matching construction. The seed-level PA theorem thus concerns the very same kind of ground array used in the categorical and designated Z2 arguments.

## New source

- `MLEST/FirstFiniteArithmetic.lean`: represented finite bijections; member, sum and product equivalences; exact cardinal equations; full seed PA.
- `MLEST/FirstArithmeticSyntax.lean`: independent free slots 0,1,2; exact first-language queries for `FirstSum` and `FirstProduct`; no second-membership tests.
- `MLEST/FirstPASeedArrays.lean`: existence of the standard seed with PA and the arithmetic-seeded ground arrays using that seed.
- `AuditFirstPASeed.lean`, `scripts/check-first-pa-seed.sh`, `.github/workflows/check-first-pa-seed.yml`: intermediate compilation and dependency checkpoint.

Principal drafted endpoints: `MLEST.FiniteUniversalSeed.seed_firstPA` and `MLEST.Reference.exists_ground_arrays_with_firstPA_seed`. Neither adds a mathematical hypothesis beyond those of the original seed construction (the former explicitly takes the seed bijection). Neither is a checked theorem in this environment.

## Remaining work

1. Reify the exact zero, successor, addition and multiplication functionality and the PA recursion equations in the native first-membership language, and transfer them from the initial seed through every elementary ground link, then the shifted auxiliary frame. The `FirstArithmeticSyntax` atom queries are infrastructure for this, not the transfer theorem.
2. Transfer induction by compiling the arithmetic formulas (including arbitrary number parameters) into native first-language formulas, or by transferring all closed PA induction instances. Use the exact full `NatObj` sort rather than the designated Z2 domain. Do not assume its external standardness. The dummy `Unit` set-sort quantification is semantically trivial, but its elimination must be justified for the existing `Z2Ind` predicate.
3. Obtain `HasFirstPA` in the same extracted frame as the previously drafted categorical and internal Z2 endpoint; integrate the new seed constructor into the named arithmetic categorical diagram. Reify the expanded theory, perform higher-level assembly, and prove the final reference syntactic consistency theorem.
4. Compile all added source and resolve elaboration errors, then run the five locks and seven semantic audits. Resolve the inherited frozen manifest discrepancy against a trusted baseline without silently replacing it.

## Verification

The new checkpoint script was attempted. The existing category-kernel source manifest, the prior checkpoint manifests, and the new manifest passed before the script reached `lake build`. The inherited frozen manifest still fails and is unchanged. Previously existing finite prefix tests were rerun (43,740 cases; 1,620 reindexing cases); these are not tests of the new cardinality proofs. `bash -n` passed. The build stopped at `lake: command not found` (exit 127). No Lean elaboration or kernel check of the new code occurred. No checkpoint PASS marker was created. The new code may contain elaboration errors. No claim of final consistency or completed semantic audits is made.
