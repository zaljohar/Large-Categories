# MLEST stage-local arithmetic transfer — uncompiled checkpoint

## Target and scope

Preserve the corrected kernel-checked two-level baseline, all later categorical drafts, and the agreed expanded target, including internal Z₂ as a target axiom. This checkpoint does NOT claim the full consistency theorem. It extends `MLEST_Named_Arithmetic_UNVERIFIED.zip` by new files only.

## Mathematical argument

For a named stage i, write r for the auxiliary membership relations and ρ for its six arithmetic names (stage, number set, zero, successor, addition, multiplication).

The arithmetic number guard on a label x is r₅(ρ₀,x) ∧ r₈(x,ρ₁). The arithmetic set guard on a code s is r₆(ρ₀,s) ∧ ∀x(r₅(ρ₀,x) ∧ r₈(x,s) → r₈(x,ρ₁)). The latter covers every available subset of the designated number domain; it is not an externally chosen smaller family. Operation tests use r₈ on the named code and a Kuratowski pair or nested triple formed using r₇ restricted to labels of that stage.

`StageArithmeticAtoms` implements these finite formulas and gives correctness lemmas under a stage-label embedding. The singleton and doubleton queries use scratch slot 4, the pair uses 2 and 3, the triple additionally uses 1, and the graph query uses 0. Explicit avoidance hypotheses ensure that none of these scratch binders captures an arithmetic input. The main compiler uses slots ≥5 and allocates one fresh slot at each recursion depth, keeping the number and set de Bruijn environments separate. Literal seed parameters are not variable slots.

`StageArithmeticCompiler` implements an exact interpretation of every relational arithmetic formula with arbitrary alternating number/set quantifiers, with a proof draft by induction on syntax. The whole universal closure of an instance is expressed by a single finite formula (using the earlier `closeRel` construction). The dummy values for initially unassigned number and set variables are zero and the entire number-domain code. The compiled sentence lies below auxiliary level 9.

`GroundStageArithmeticReading` builds the semantic reading directly using `atNode_guard`, `atNode_mem`, `codeNode_at_view`, `codeNode_test`, and exact ground numeral/graph laws. No external powerset is asserted for the countable reservoir. The `arithmetic_sentence_ground` equivalence allows `NamedStageDiagram.transferAt` to transfer each universally closed sentence to the same named tuple at any integer stage. `shifted_arithmetic_schemas` transfers the full impredicative comprehension and induction schemes when an exact semantic reading exists there.

`StageArithmeticBase` handles the seven finite axioms in the existing `ArithBase`: zero not a successor, injective successor, predecessor alternative, and the addition/multiplication recursion equations. The reified first-order formula is translated with the existing arithmetic function-term elimination and then with the same stage compiler. Full Z₂ follows from the transferred base, comprehension, induction, nonempty set sort and set extensionality.

`NamedLowerArithmeticReading` supplies a concrete reading given an aligned `NamedLowerData` record. A represented subset of the designated lower domain has its unique assigned reservoir code, via the existing assignment bijection. Conversely every reservoir code satisfying the subset guard corresponds to such a represented subset. This proves exactness of the set quantifier range, including the entire number domain. Lower graph exactness and first finite sets supply the graph-test equivalences. The represented-set subtype gives set extensionality. The earlier `LowerArithmetic.hasZ2` bridge then yields actual `HasZ2` of the frame.

### Precise conditional endpoint

`MLEST.Reference.NamedStageDiagram.NamedLowerData.internal_z2` takes an aligned record and the ground Z₂ theorem. The record contains the exact existing `LowerArithmetic` data and equalities identifying its four graph/domain sets and zero with the transferred names. **Its existence has not been proved.** This is not a new target axiom. The checkpoint also does not prove `HasFirstPA` on the entire first-natural domain or the all-level expanded consistency theorem.

Next: transfer graph totality, uniqueness, exactness/no-junk, and first-natural/zero/successor properties from the ground names; define successor, addition and multiplication by their unique values; assemble `NamedLowerData`. Then combine its `internal_z2` result with the same diagram's categorical endpoint, establish first PA, and complete higher-level reification and soundness.

## New modules

- `MLEST/StageArithmeticAtoms.lean`
- `MLEST/StageArithmeticCompiler.lean`
- `MLEST/GroundStageArithmeticReading.lean`
- `MLEST/StageArithmeticBase.lean`
- `MLEST/NamedLowerArithmeticReading.lean`

## Evidence and limitations

All 81 entries in the corrected category baseline manifest and all later source manifests checked successfully. New manifest and shell syntax checked. Existing arithmetic-prefix sanity script executed: 43,740 prefix checks and 1,620 induction valuation reindexing checks passed. These are the existing tests, not new tests of the compiler's Lean elaboration. The actual checkpoint driver exited 127 at `lake: command not found`. No new Lean proof has been kernel-checked. Source delimiter and admission scans are only static sanity checks. The inherited `MLEST/Specification.lean` hash mismatch in `frozen.sha256` remains and was not repaired or re-frozen. The new workflow targets the intermediate theorem only and cannot certify final consistency. Five locks and seven semantic audits remain pending for the expanded theory.
