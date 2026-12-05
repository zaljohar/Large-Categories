# Seven-part semantic review

This record reviews the combined `HasCompleteMRPPT` endpoint against the
mathematical requirements in the handoff. The local checks are reproducible
with `bash scripts/check-mrppt-complete-semantics.sh`. The kernel replays and
Comparator verdict are separate evidence. This record is not a third-party
mathematical certification.

| Area | Coverage |
| --- | --- |
| 1. Frozen base | The frozen baseline and checkpoint source hashes still match. The model theorem retains `ExpandedTheory`, the self-containing `HasInternalCat`, and `HasAllInternalFunctorCategories` on the same `A` and `m`. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the combined endpoint's transitive axiom report. |
| 2. Syntax and coding | `DefAt` supplies a frozen `Formula A` with a checked membership bound and an evaluation equivalence. The fixed-language splicer uses the proved unary renaming and satisfaction lemmas. The semantic test places an arbitrary unary formula under a carrier quantifier. Exact binary, ternary, and quaternary codes use first-membership pairs and their coordinate laws. The tactic's reserved variable slots constrain the generated formula templates. Already-written unary formulas may have arbitrary finite syntax. |
| 3. Category and carrier | `Presheaf` and `PHom` retain the fiber and action typing, totality, naturality, and finite representation fields. Identity and composition are relational operations. The audit extracts the actual self-containing Cat₂ witness and obtains both specification packages at its `CatFields` on the same carrier. |
| 4. Finite levels | The fixed-language predicates are readouts of bounded formulas, and `finite_presheaf_iff_def`, `finite_map_iff_def`, and `finite_pred_iff_def` connect them to exact representation. The tests exercise same-language composition, mixed-level stage codes, and cofinal representatives. Transition representations retain the decoded-action equality in their defining graphs. |
| 5. Graded universality | The exponential comparison is a Hom equivalence. Powers and truth use actual subobjects, via their stable predicates. Dependent products use an over-base Hom on the pullback. Quotient equality is detected by the decoded family, and naturality is tested against the Hom, subobject, and slice readouts. The truth pullback and the dependent base/section conditions identify the classifiers inclusively on the entire represented category. |
| 6. Exactness and logic | The specifications list finite limits, disjoint stable coproducts, images, pullback-stable surjections that coequalize their kernel pair, and effective quotients. A fixed language has represented mediating maps. Predicate implication and both quantifier adjoints use the presheaf restriction formula, with both Beck–Chevalley equations and Frobenius. |
| 7. Dependencies and endpoint | The manifest revisions are checked against the actual dependency checkouts. A separately elaborated type check states the full model conclusion. The complete endpoint exports target both the theorem over a fixed expanded model and the same-carrier existential theorem. See `STATUS.tsv` for the replay and comparison outcomes. |

The specification describes an external graded hierarchy of represented
presheaves. Its common-stage equivalences allow raising the membership level.
The Comparator fixture is separately compiled and uses the shared Lean
specification, whose expanded conjunction is also checked by Lean in the
fixture. The fixture does not import the solution's `Complete` module.
