# MLEST expanded consistency: corrected Lean proof

**Status: Lean 4.36.0 kernel verified.** See [Expanded verification results](EXPANDED_VERIFICATION.md) for checker scope, source provenance and pending independent checks.

## Endpoints

`MLEST.Reference.FinalExpanded.two_level_exists`: one countable carrier satisfying `TwoLevelTheory`, including first-natural PA and the internal full second-order arithmetic scheme.

`MLEST.Reference.FinalExpanded.expanded_model_exists`: `ExpandedModelExists`, with every adjacent membership level on one nonempty carrier, unrestricted UC, all other original adjacent axioms, first finite sets and powersets, fixed-container comprehension, exact second-level composition table, PA on the entire first-natural domain and internal full Z2.

`MLEST.Reference.FinalExpanded.expanded_model_with_categories`: the same model also contains the specified internal category of all coded categories (including itself as an object) and the represented cylinder functor categories. It does not assert unrestricted evaluation or all external functors.

`MLEST.Reference.FinalExpanded.expanded_reference_consistent`: nonderivability of falsity in the explicit reference calculus for the first-order presentation defined in `FinalExpandedSoundness.lean`. This is a model-to-syntax theorem in Lean, not an arithmetization inside ZFC.

## Mathematical integration

1. The finite/universal first-membership seed admits the usual cardinal arithmetic on its finite ordinals. The relational descriptions of sum and product are native first-language formulas. The entire first-natural PA scheme is reified in `FinalArithmetic.lean`. Each ground elementary extension preserves these sentences; the stage compiler transfers them to the shifted upper stage. This transfers PA even when the first-natural domain is nonstandard.
2. Use the *same* PA seed in the ground array construction which reserves both the mixed composition tables and the designated arithmetic seed codes. The designated arithmetic sort and every represented subset of that sort form the ground reservoir Z2 model. The previously drafted named transfer and graph extraction produce HasZ2 on the shifted frame, while the exact-table transfer produces HasCompositionTable on that frame. The final two-level theorem connects these dependencies rather than combining separately constructed models.
3. Every extra law can be reified by a first-order formula using only the first two memberships. First powersets have a single formula. Each fixed-container comprehension instance is expressed with an existential code and a universal equivalence, with every literal parameter universally abstracted. The exact composition table is reified by flattening its existing two-sorted query onto the one carrier, with even and odd variable namespaces. The PA operations have first-language relational formulas; both arithmetic schemas are compiled with quantifier guards. For Z2, five common names represent the number code, zero, successor, addition and multiplication graphs. The graph laws ensure totality, uniqueness, exactness and the first-natural compatibility required by InternalArithmetic. Every arithmetic sentence is evaluated against precisely those names. The second set sort is all represented subsets of the designated domain. These are finite first-order schema instances, not infinitary formulas or external subsets.
4. `NamedPreservation` carries the entire set of these low laws and the five common names through the elementary enlargement and assembly. At the ultraproduct, the original base axioms hold eventually at every fixed finite level, and every additional low law holds at each component with the designated names. The reification equivalences recover ExpandedTheory. The categorical construction then applies on the final carrier itself, so the category-of-categories and functor-category conclusions are simultaneous with all levels and arithmetic.
5. The final reference calculus is obtained by parameterizing the original proof calculus over its axiom set. Its membership-only presentation adds the finite-set existence scheme and existential closures of finite conjunctions of the extra laws. Each such conjunction uses the same five witness names. This scheme is equisatisfiable with the usual presentation by five fresh constant symbols (compactness); it is not asserted that every model of the existential finite-conjunction scheme already has one tuple satisfying the whole scheme in that same model. The stronger same-witness semantic endpoint is separately specified and proved in the draft. The syntactic soundness argument needs only the forward direction from the stronger model. An independent frozen-reference fidelity audit is still required; this new reference presentation is not silently identified with the earlier frozen specification.

## Files added

* `MLEST/FinalArithmetic.lean` — native PA/compiler and transfer.
* `MLEST/FinalZ2.lean` — exact native named Z2 laws, decoding.
* `MLEST/FinalExpandedModel.lean` — complete model target and categorical consequences.
* `MLEST/FinalExpandedSoundness.lean` — reference axiom presentation and syntactic endpoint.
* `AuditExpandedComplete.lean` — entry point with exact theorem and axiom checks.

Run `lake build MLEST.FinalExpandedSoundness` and `lake env lean AuditExpandedComplete.lean` with the pinned Lean/Mathlib toolchain. The existing root and prior source are unchanged; the default build of the older base alone is not evidence for these new endpoints.

## Scope

The final statements require no additional large-cardinal axiom or `HasCylinderGeometry` hypothesis. Internal Z2 concerns all subsets of the arithmetic domain represented by second-level codes in the model. The reference consistency endpoint proves nonderivability of falsity in the declared calculus.
