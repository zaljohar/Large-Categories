# Arithmetic-seed checkpoint — UNVERIFIED

## Scope

This increment starts from `MLEST_Triple_Filler_UNVERIFIED.zip` and preserves the supplied checked set-category baseline and every previous archive file byte-for-byte. The agreed target is unchanged: the exact categorical assertions, all adjacent MLEST levels, `HasFirstPA`, and `HasZ2`. Internal Z2 is retained as an axiom of the intended theory, but not as a premise of an unconditional consistency endpoint. No new proof here has been compiled.

## Mathematical point: standard ground arithmetic versus the full first-natural domain

At a later ground stage, the first-membership predicate `NatObj` can have nonstandard elements. In fact the existing fresh-witness construction creates new witnesses to infinite definable classes. Taking the full external powerset of the whole first-natural domain is therefore not a legitimate way to establish full second-order induction. Instead reserve a designated copy of the standard natural numbers at each ground stage. Its labels are transported from the finite/universal seed by the actual ground-chain elementary embeddings. The finite-extension stability theorem ensures that the first extension of the nth numeral consists of exactly the earlier numeral labels even in the later stage. Consequently each is a `NatObj`, zero has an empty first extension, and the successor relation is first-membership adjunction.

For each stage k reserve the following five subsets of its carrier:

* The range of the standard numeral labelling.
* Exactly the first-pair codes `(n,n+1)`.
* Exactly the first-triple codes `(n,m,n+m)`.
* Exactly the first-triple codes `(n,m,n*m)`.
* The empty subset.

The graphs are literal subsets in the ground metatheory, not claimed to have first-membership representatives. The finite family is countable, so the existing `reservoirAt`/`rowAt` recursion admits it as the `extra` argument alongside all incoming mixed composition tables. No change to the matching construction is needed.

The full-powerset arithmetic reference model on the standard labelled domain satisfies Z2, including arbitrary number and set parameters. Every restricted reservoir containing the empty subset has the arithmetic base, set extensionality and full induction because the ground number domain is standard. Comprehension for such a restricted reservoir is NOT automatic. It requires the pending elementary interpretation of arithmetic syntax in the reservoir language.

## New files

| File | Purpose |
|---|---|
| `MLEST/GroundArithmeticSeeds.lean` | Standard numeral labels, their preservation, exact seed sets, full-powerset reference Z2, induction for restricted reservoirs, simultaneous ground-array construction. |
| `MLEST/ArithmeticRelationalSyntax.lean` | Term elimination into a relational arithmetic syntax with separate number and set de Bruijn stacks, with semantic equivalence for the complete reified source formula language. |
| `MLEST/LowerArithmeticTransport.lean` | Conditional extraction of the existing `InternalArithmetic` record from lower-stage exact graph data, plus the number-sort and set-sort isomorphisms. |
| `MLEST/ArithmeticSeedCheckpoint.lean` | One categorical diagram arising from the arithmetic-seeded arrays. Does not claim `HasZ2` or `HasFirstPA`. |

### Precise new theorem statements

* `MLEST.Reference.exists_ground_arithmetic_arrays`: supplies the ground arrays with every arithmetic seed in the corresponding reservoir, as well as all original hulls and mixed tables in `GroundArrayData`.
* `MLEST.Reference.ArithmeticSeed.full_model_z2`: full Z2 on the external standard-number reference structure, with the full external set sort.
* `MLEST.Reference.ArithmeticSeed.induction`: full reified arithmetic induction on the standard number domain for an arbitrary restricted reservoir.
* `MLEST.CompositionArithmetic.ArithmeticRelational.formulaQ_correct`: function-term elimination preserves arbitrary reified arithmetic formulas, including quantified set variables.
* `MLEST.CompositionArithmetic.LowerArithmetic.hasZ2`: IF the lower-stage data `C : LowerArithmetic F` and its full `Z2 C.model` are supplied, then `HasZ2 F.membership` follows (with first finite sets). The range of `F.b` determines the entire set sort; no subfamily of the represented subsets is substituted.
* `MLEST.Reference.exists_seeded_categorical_diagram`: combines the categorical checkpoint and the ground arithmetic seed reservations on the same auxiliary diagram. This draft theorem depends on the earlier unverified exact-table and cylinder proofs.

## Next precise obligations

1. Translate the relational arithmetic formulas to the auxiliary reservoir language with guarded label and code quantifiers. Prove semantic correctness and the universal comprehension/induction schema transfers, using the genuine elementary hull and the ground-array diagram. The arithmetic code witnesses must be chosen once, not separately for each instance of comprehension.
2. Obtain the required `LowerArithmetic` data and `Z2 C.model` on the extracted lower stage. Invoke `LowerArithmetic.hasZ2` on that same frame.
3. Separately prove `HasFirstPA` on the full first-natural domain, using its first-bijection addition and multiplication definitions. The standard designated ground domain is not a substitute for this endpoint.
4. Reify and preserve all expanded named laws through the higher membership levels; finish the independent reference soundness/consistency theorem.
5. Resolve the inherited mismatch in the frozen specification manifest against a trusted baseline and run compilation, the five locks and seven semantic audits.

## Verification and integrity

`bash -n scripts/check-arithmetic-seeds.sh` passed. New source SHA-256 checks passed. The checked set-category baseline manifest and previous triple-filler manifest passed. A static comment-stripped scan found no `sorry`, `admit`, or custom `axiom` declarations in the new mathematical source. Delimiter checks passed. No such scan establishes elaboration or kernel correctness.

The checkpoint script was actually attempted and stopped with `lake: command not found`. Its marker is explicitly limited to arithmetic seeds and conditional transport. No PASS marker was produced. The original `frozen.sha256` mismatch for `MLEST/Specification.lean` persists; both the file and manifest remain unchanged. No independent kernel checks or final semantic audits were performed for this increment.

Run `.github/workflows/check-arithmetic-seeds.yml` or `lake exe cache get && bash scripts/check-arithmetic-seeds.sh` in a suitable Lean environment. Even a successful run will certify only this checkpoint, not the expanded consistency result.
