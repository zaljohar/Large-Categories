# MLEST: three-simplex and internal functor-category checkpoint

**Status: uncompiled Lean proof draft.** This extends `MLEST_Pair_Filler_UNVERIFIED.zip` without changing any previous file. The corrected set-category baseline remains the latest supplied kernel-checked source; the intervening exact-table and categorical modules remain unverified. No five-lock or seven-semantic-audit verdict is asserted.

## Mathematical construction

Let F,G,K be represented cylinder functors A × [1] → B with compatible adjacent restrictions. Apply the represented pair-filler construction to F,G and G,K, obtaining two faces T (012) and U (123). Let H be U restricted to its long edge (13). The existing triangle-source equation gives that F and H are compatible. Apply pair filling once more to F,H to obtain V (013).

The common edge 12 of T and U is G. The common edge 01 of T and V is F. The common edge 13 of U and V is H. Exact labelled restrictions imply equality of the object and arrow graphs on those shared labels. In particular this is agreement on identity edges too. These three faces cover every vertex and every arrow label of [3]. For each of the finitely many labels, read the corresponding graph of one of the three fixed face functors; assemble the resulting base maps by finite unions of tagged graph formulas. The choice of a face does not alter the relation, by common-edge agreement. The representability argument therefore uses fixed-container comprehension, not arbitrary external function comprehension.

Each source, target and identity law reduces to a face containing the given edge or vertex. Each triangle law also reduces to such a face, except 023. For this remaining case let f:x→y and g:y→z be base arrows and h=g∘f. Let i=1_x. Write X=W(i,01), Y=W(f,12), Z=W(g,23). The face 012 gives W(f,02)=Y∘X by the base right-unit equation f∘i=f. The face 123 gives W(h,13)=Z∘Y by h=g∘f. The face 013 gives W(h,03)=W(h,13)∘X by h∘i=h. Associativity in B gives W(g,23)∘W(f,02)=W(h,03). These are precisely the remaining graph composition equations. All four functoriality laws now hold. The exact graph fields yield a functor record; its restrictions to 012 and 123 are the original records, by the exact graph equations. This supplies the triple field of CylinderGeometry.Fillers. Together with the previously drafted unique pair filler, the full geometry conclusion follows.

## New Lean source

- `MLEST/InternalCylinderTripleCover.lean`: generic finite face-cover gluing, three-face overlap and finite triangle coverage.
- `MLEST/InternalCylinderTripleCandidate.lean`: build the three two-faces from the pair-filler theorem, obtain common-edge graph agreement, and assemble the exact represented object and arrow maps.
- `MLEST/InternalCylinderTripleLaws.lean`: source, target, identity and all composition laws; the missing triangle uses target associativity.
- `MLEST/InternalCylinderTripleFiller.lean`: exact face restrictions, triple filler existence, full cylinder geometry, and the combined categorical endpoint.

Principal proposed declarations:

- `MLEST.CompositionArithmetic.InternalCat.ConcreteCylinderSystem.triple_filler_exists`
- `MLEST.CompositionArithmetic.InternalCat.has_concrete_cylinder_geometry`
- `MLEST.CompositionArithmetic.InternalCat.internal_functor_categories_of_table`
- `MLEST.CompositionArithmetic.InternalCat.internal_cat_endofunctors_of_table`
- `MLEST.Reference.exists_countable_frame_with_all_internal_functor_categories`

The last declaration has no mathematical hypothesis in Lean. Its conclusion is a single countable two-level frame with Ext1, AtLevel2, IndL1, FirstFiniteSets, FirstPowersets, FixedContainerComp, HasCompositionTable, HasInternalCat, and HasAllInternalFunctorCategories. The conditional model theorem from the earlier source remains unchanged; the new declaration is intended to discharge its geometry premise, not revise the old theorem. No new axiom declaration is used. The theorem does NOT assert evaluation, Cartesian closedness of the entire category, internal PA/Z2, higher-level MLEST, or final syntactic consistency.

## Checks and remaining work

`python3 scripts/check-triple-filler-faces.py` independently checks finite face intersections and coverage (4 vertices, 10 edges, 19/20 covered interval triangles), and tests 43,200 composition equations with S3 as a noncommutative target, including 2,160 omitted-triangle equations. These tests are examples/sanity checks, not a proof for arbitrary represented categories. The proof of arbitrary-category gluing is the argument above and its new Lean draft.

All previous repository files, including the original frozen specification and manifest, remain unchanged. The supplied category-kernel source manifest and the subsequent exact-table, internal-category, functor-category, concrete-cylinder, coherence and pair-filler manifests pass. The older `frozen.sha256` manifest fails on `MLEST/Specification.lean`; this inherited mismatch is not resolved by updating the hash. The final certification gate must remain blocked until a trusted baseline resolves it.

Local compilation cannot run because `lake` is not installed. The new Lean text may contain elaboration errors; absence of explicit admissions in the new source is only a static check. The GitHub checkpoint calls `scripts/check-triple-filler.sh`, which checks the manifests, runs finite tests, builds `MLEST.InternalCylinderTripleFiller`, checks `AuditTripleFiller.lean` with trust zero, runs the paranoid checker and checks axiom reports. It is a categorical checkpoint only. The full five-lock and seven-audit protocol for the expanded theory is not yet ready. No PASS artifact is supplied for this new checkpoint.

The remaining priorities are compilation/correction of all the categorical drafts, internal PA and full Z2 in the same model, preservation of the additional named schemes through every higher level, and an independently specified final syntactic consistency endpoint. The intended metatheoretic bound remains ZFC; it has not yet been formally established for the entire expanded theory.
