# MLEST: named arithmetic witnesses and closed schemas (uncompiled checkpoint)

## Baseline

This update extends `MLEST_Ground_Z2_UNVERIFIED.zip`. All pre-existing files are preserved byte-for-byte, including the corrected category-kernel baseline, the frozen specification, and its inherited mismatching manifest. The supplied baseline's kernel results do not extend to the subsequent drafts.

## New argument

1. For every ground stage k, choose six auxiliary names: its index, the reserved numeral-domain code, the zero label, and the three operation-graph codes. Unlike an arbitrary selection of names after elementary enlargement, these are chosen jointly before taking the finite-support ultrapower.
2. For each integer coordinate i, take all six ultrapower representatives at the same coordinate. Every finite-arity first-order formula true of the ground tuples at every k is true of this tuple by the finite-support Los theorem. `point_tuple_realize` and `point_tuple_sat` express this fact in the native and repository languages.
3. Include the countable collection of all these named points in the seed for the marked elementary-hull construction. This preserves positive first-order formulas and gives a restricted shift moving the entire tuple at i to the tuple at i-1. `exists_named_stage_diagram` constructs the diagram, retaining the previous parameter-free universal transfer as well.
4. Transfer the four reservoir-containment laws and the two zero-label incidence laws. At the lower stage, assignment surjectivity gives actual upper-stage representatives of all four named subsets. These are not just arbitrary subsets formed after the shift. The number-domain subset is nonempty.
5. Separately, define a finite index bound for relational arithmetic formulas, and universally close the number and set parameters by quantifying finite prefixes of the two de Bruijn environments. The `closed_comprehension_iff` and `closed_induction_iff` drafts express the exact original semantic schemes as truth of families of finite closed relational formulas. No restriction on number or set parameters, or on quantifier alternations, is introduced.

## New Lean declarations

- `MLEST.OrderedCylinder.point_tuple_realize`, `point_tuple_sat`
- `MLEST.Reference.GroundArrayData.exists_named_stage_diagram`
- `MLEST.Reference.NamedStageDiagram.arith_code_at`, `arith_zero_at`, `arith_zero_in`, `lower_named_represented`
- `MLEST.Reference.exists_named_arithmetic_categorical_diagram`
- `MLEST.CompositionArithmetic.ArithmeticRelational.closeRel_correct`, `indQ_correct`, `closed_comprehension_iff`, `closed_induction_iff`

The combined theorem is an intermediate endpoint. It includes ground Z2, the previous categorical conclusions and named code representability in the same shifted diagram. It does **not** assert shifted HasZ2 or HasFirstPA. The new theorem statements are not extra axioms of MLEST.

## Next exact obligations

- Encode stage-local arithmetic quantifiers and graph tests as auxiliary formulas, using relation 5 for the stage carrier, relation 6 for the stage reservoir, relation 7 for first membership, relation 8 for reservoir incidence. Restrict the set sort to every reservoir code whose members lie in the named number domain, not just selected subsets.
- Transfer operation totality, functionality, exact graph coverage and the first-membership numeral properties, extracting a `LowerArithmetic` record with those actual named sets. Transfer every closed relational comprehension and induction instance and the arithmetic base equations using one fixed tuple of seed witnesses. Apply `LowerArithmetic.hasZ2`.
- Establish HasFirstPA on the entire first-natural domain, preserve the full expanded first-order specification through higher-level assembly, and prove the final reference syntactic consistency theorem. No new large-cardinal assumption is planned. Internal Z2 remains an explicit target axiom by agreement.

## Verification

New mathematical modules: `NamedStageShift.lean` (144 lines), `NamedArithmeticSeeds.lean` (130 lines), `ArithmeticClosedSchemas.lean` (236 lines), total 510 lines. `AuditNamedArithmetic.lean` and the new workflow `check-named-arithmetic.yml` are an intermediate checkpoint only.

All previous category-kernel and incremental source manifests, and the new source manifest, passed locally. `bash -n` passed. `scripts/check-arithmetic-prefix.py` passed 43,740 finite prefix cases and 1,620 induction-index checks; these are finite sanity checks only. The inherited `frozen.sha256` still fails at `MLEST/Specification.lean`. No file or manifest was silently repaired.

The build attempt failed before elaboration: `lake: command not found`. The new proof scripts may contain type/elaboration errors. No new kernel results, five-lock pass, semantic audit pass or final expanded consistency proof are claimed. The workflow requires actual successful builds and axiom-dependency checks before writing its intermediate PASS marker.
