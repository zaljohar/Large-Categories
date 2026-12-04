# MLEST: exact arithmetic graph extraction (uncompiled checkpoint)

## Target
The baseline is `MLEST_Stage_Arithmetic_Transfer_UNVERIFIED.zip`, which itself incorporates the supplied checked two-level/set-category baseline. The new modules aim to discharge the `NamedLowerData` hypothesis of `NamedLowerData.internal_z2`. No prior source or specification is modified. Internal Z2 remains an axiom of the intended expanded target, not an external hypothesis of the proposed model existence theorem.

## Mathematical argument
For the named lower-stage sets N, S, A, M, define R_S(x,y) to hold when a first-pair code of (x,y) belongs to S. Define R_A(x,y,z) and R_M(x,y,z) analogously using first-triple codes. Use the first-order law consisting of:

1. Every member of N satisfies the repository's `NatObj` predicate; the named zero belongs to N and is first-empty.
2. For each x in N, R_S has exactly one output y in N. Every member of S is a pair of elements of N.
3. R_S(x,y) for x,y in N implies the first-membership `Succ` relation.
4. For each x,y in N, R_A and R_M each have exactly one output z in N. Every graph entry is a triple of elements of N.

All these clauses hold for the standard numeral seeds at each ground stage. Existence of tuple codes follows from first finite sets; uniqueness of outputs follows from coordinate recovery and injectivity of standard numeral labels. Their first-membership properties follow from `StandardNumerals`.

`ArithmeticGraphLaws.lean` represents these laws by finite formulas. Its compiler restricts quantifiers to the stage label sort, reads first membership through auxiliary relation 7 and graph membership through auxiliary relation 8 with the appropriate fixed named code. The native source formula is closed; the proof of compiler correctness requires agreement only on free variables, so the stage index need not be a label. Tuple scratch slots 0–4 are disjoint from the outer graph-law binders 5–9 and from the scoped naturalness binders. The transfer is first-order and does not quantify over truth predicates or external subsets.

`ArithmeticGraphExtraction.lean` supplies the ground truth proof, transfers the finite law by `NamedStageDiagram.transferAt`, and interprets it on the extracted lower stage. The operations are defined by classical choice of the unique represented output. For example, if p belongs to S, absence of junk gives x,y in N with Pair1(x,y,p); uniqueness of the output identifies y with succ(x). Conversely, the chosen output has a graph witness q, and first extensionality gives equality of all pair codes of those same coordinates, so p=q and p belongs to S. The same argument with two nested pairs applies to the binary graphs. Thus the exact graph equations in `LowerArithmetic` follow in both directions.

The `exactLowerData` declaration aligns all four sets and zero with the original named tuple. Applying the prior `NamedLowerData.internal_z2` theorem is intended to produce `HasZ2` on the same frame. The last declaration, `MLEST.Reference.exists_countable_frame_with_categories_and_z2`, combines this with the named categorical construction, without external Z2, an aligned-record premise, or cylinder geometry premises.

## Scope of the endpoint
The new declaration targets one countable two-level model with both extensionalities, ordinary and fixed-container comprehension, conditional Uniformity, UV2/UP2/UC2, first-language induction, first finite sets/powersets, the exact composition table, an internal category of categories, all coded internal functor categories and internal Z2 on a designated number domain. It does NOT claim `HasFirstPA` (PA on the entire first-natural domain), the full higher-level `Theory`, or syntactic consistency of the expanded theory. Those require separate formal work.

## Verification
* Source manifests: checked successfully, including the supplied category-kernel baseline and all subsequent checkpoint manifests.
* Frozen manifest: `MLEST/Specification.lean` still fails its inherited checksum; `Challenge.lean` passes. Neither was changed.
* Shell syntax and static scan of new modules for admitted proofs: passed.
* Existing prefix and induction sanity tests: 43,740 and 1,620 cases passed. They do not test the new compiler or graph extraction.
* Attempted `bash scripts/check-arithmetic-graph-extraction.sh`: exit 127, `lake: command not found`. No compilation, kernel verification or new axiom-dependency results exist. The new modules are proof drafts and may need elaboration repairs, in particular the simplification-based semantic law lemma. The checkpoint workflow checks the combined theorem; the full five-lock and seven-audit protocol remains pending.

Use `.github/workflows/check-arithmetic-graph-extraction.yml` or run `lake exe cache get` followed by `bash scripts/check-arithmetic-graph-extraction.sh` in a Lean 4.36.0 environment. A checkpoint pass is not final certification. The intended upper bound remains ZFC, but is not established by this uncompiled artifact.
