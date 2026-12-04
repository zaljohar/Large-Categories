# Expanded MLEST — forcing-free construction and further Lean source

## Status

This update replaces the earlier proposed forcing construction with a countable two-sorted reservoir construction at the mathematical level. The original and expanded specifications are unchanged. The mathematical argument is in `extensions/ForcingFreeConstruction.md`. It is not a finished formal consistency proof. No new theorem is certified as kernel checked. The final verification gate remains intentionally red.

## New draft Lean modules

- `EnlargementWithCopy`: retains the actual elementary copy already constructed by the original countable enlargement theorem. The original proof file is untouched.
- `AdvanceWithAgreement`: retains agreement with all old membership relations after a new relation is assigned.
- `NamedPreservation`: transports any family of first-order formulas of levels 1 and 2 along successive elementary copies and the final ultraproduct, retaining a single common tuple of named witnesses.
- `TwoLevelCompletion`: converts a countable two-level model into the original finite-stage invariant, gives generic named completion and a concrete first-powerset application.
- `MixedTable`: explicit bounded computation of the entire mixed-stage composition predicate, including category laws, functor laws and graph exactness. `table_from_mixed_range` reduces existence of the exact table to membership of the shifted computed subset in the assignment range; the semantic table-equivalence hypothesis is no longer needed for this intermediate theorem.
- `ReservoirHull`: countable elementary substructure of the full two-sorted powerset structure, retaining every label and any prescribed countable family of subsets; separation for first-order queries with hull parameters.
- `ReservoirMatching`: reserved bijection between distinct stage carriers, given the explicit fresh-choice properties on the unmatched sides.
- `FixedEnumeration`: a fixed-member set is itself fixed and internally finite, given first-order transport, extensionality and enumeration laws, and a moved internal index.

## Why this is a different construction

Instead of imposing |P(D_i)|=|D_k| by forcing, choose all D_i countably infinite. Choose the countable reservoir R_i as the set sort of an elementary substructure of (D_i,P(D_i)) containing all labels, all first-definable subsets, infinitely many nondefinable subsets, arithmetic graph sets and all incoming mixed composition tables. First construct b_(h,i) for h<i, THEN choose R_i. Reserved matching from D_k onto R_i is countable and uses the fresh witnesses supplied by elementary enlargement. Full second-order arithmetic is inherited by the two-sorted elementary substructure, not by assuming that a countable reservoir contains the full external powerset of omega. The shifted C_(i,k) subset is in the preceding reservoir by this seed condition. Unrestricted UC remains protected by internal finite stability and the moved-index enumeration argument.

## Remaining formal work

1. Formalize the base first-extension structure with precisely finite subsets and the universal extension, including first arithmetic. Construct the nested countable elementary chain with fresh witnesses, and the actual reservoir and assignment arrays; discharge the fresh supply and finite stability requirements.
2. Encode the auxiliary structure and prove the existence of its Skolem hull and order indiscernibles, including the induced automorphism. This is the main remaining construction task. A concrete multi-sorted structure with an index/natural sort, label sort, subset sort, stage arrays and an internal enumeration relation should avoid formalizing forcing or a whole model of set theory.
3. Derive all the existing `ShiftFrame` input laws, including reservoir separation for translated formulas, actual shifted table-range membership, adjacent uniformity, UV/UP, unrestricted UC via internal finite representation and stability, and the simultaneous arithmetic code construction.
4. Reify every extra axiom and arithmetic schema in first-order syntax, with common witnesses, and prove its semantic correspondence. The generic named-preservation proof is written, but does not yet identify the entire family defining the expanded theory. Prove the actual `ExpandedModelExists` theorem. Prove the claimed categorical internal existence theorems separately.
5. Prove independent expanded reference satisfaction and syntactic consistency, and run the five-lock and seven-audit infrastructure on the final concrete theorem. The original verification does not certify the extension.

## Local checks

The new code is unelaborated. `lean`, `lake` and `elan` are not installed; GitHub DNS resolution fails in this runtime. Static hash checks and bash syntax checks passed. No intentional admitted proof or custom axiom is present in the new modules. The audit script has been extended to print dependencies of the new intermediate theorems when the requested toolchain is available. This is NOT the final semantic audit. `scripts/verify-expanded.sh` still refuses to emit a PASS marker. No successful elaboration, kernel check, five-lock run or seven-audit run has been established for this update.
