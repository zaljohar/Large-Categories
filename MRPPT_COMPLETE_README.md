# MRPPT combined source completion candidate

> This is the incoming candidate handoff. For the current verification results, see `VERIFIED_MRPPT.md`.
This supersedes the previous **uncompiled** completion additions. The verified checkpoint is retained unchanged. The endpoint is `MLEST.MRPPT.expanded_model_with_complete_mrppt` in `MLEST/MRPPT/Complete.lean`. It includes the preceding `HasMRPPT` and explicit `CompletionAt` laws for the same-language and quotient-level obligations identified in the earlier completion README.

## Added source
- LanguageUniversal: actual same-language terminal/initial/product/coproduct/equalizer/pullback maps and universal properties.
- LanguageQuotient: class-code existence directly by comprehension, one-language-step effective quotient and higher-stage universal factorization.
- LanguageRegular: same-language Yoneda test for monicity, images, stable surjections, kernel-pair coequalizers and coproduct stability/disjointness.
- QuotientNaturality: reindexing on common-stage equivalence classes, commuting exponential/power/dependent readout squares and composition/identity laws.
- CompletionCoherence: stage preservation and graph-level compatibility.
- CompleteSpecification and Complete: combined statement and construction, for every coded site in the same expanded model.

Two previously uncompiled files, ExactCompletion and FullSpecification, have explicit identity graph arguments substituted for unresolved placeholders. Their source manifest is updated accordingly.

## Run
`bash scripts/check-mrppt-complete.sh`

For replay and Comparator after successful ordinary compilation: `bash scripts/check-mrppt-complete.sh --replay`. The new audit checks the complete axiom inventory. The Comparator reference is separately compiled against the shared specification and prior modules; it is not an independently authored mathematical specification. The existing seven semantic audit groups are not a certification of the new endpoint.

## Status
Proof scripts for the identified source obligations have been supplied, not kernel-certified. The environment lacked Lean and could not fetch the toolchain. Elaboration, type checking, proof replay and independent semantic review remain unperformed for the new combined endpoint. No new proof escape axioms are intended. Historical verification logs are for the earlier checkpoint only. The structure is an external graded hierarchy, not a single internal code for the infinite hierarchy.
