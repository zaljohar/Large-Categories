# Concrete cylinder checkpoint — UNVERIFIED

This increment builds on the supplied checked baseline `MLEST_Set_Category_Verified` and the subsequent **uncompiled** exact-table, Cat2 and conditional functor-category increments. It does not establish the complete expanded theory. No existing source, frozen specification, or target axiom has been changed. The inherited frozen specification hash discrepancy is still present.

## New mathematical source

* `MLEST/InternalProductCategories.lean`: canonical first-pair labels; the exact componentwise composition query (only two fixed second containers); product category laws, no-junk, typing, units and associativity. The endpoint `represented_category_product` retains the exact six-field `ProductPresentation`.
* `MLEST/InternalFiniteIntervals.lean`: a finite diagonal gives a label outside any specified finite list, without a global separation or Infinity hypothesis. It constructs injective finite label maps, exact finite image collections and maps, finite ordered interval categories, and their category laws. The arrow labels encode pairs i<=j; a finite list of ordered triples i<=j<=k supplies the exact composition graph. First extensionality is used for uniqueness of codes.
* `MLEST/InternalProductFunctors.lean`: every monotone finite interval map has a represented functor, and componentwise product maps preserve all four functor laws. `represented_cylinder` constructs an actual category record A×[n] with the interval and product presentations retained. `represented_cylinder_map` constructs the functor induced by any monotone map between those finite intervals over the identity of A, and gives its graph equations on the paired labels.
* `MLEST/InternalCylinderSlices.lean`: explicit fixed-container formulas for projection to the first factor and insertion at a fixed label. `product_projection_functor` and `product_slice_functor` derive functor laws. `projection_after_slice` proves the actual Comp2 equation with the canonical identity, given the corresponding typed records and graph equations.

All these theorem proofs are drafts. The relevant premises are existing structural properties (first extensionality, first finite sets, fixed-container comprehension, and the indicated category or functor records). Neither HasCylinderGeometry nor a new mathematical axiom is used for these constructions.

## Mathematical details

If C,D are represented categories, take the object and arrow carriers of C×D to be paired labels from their object and arrow carriers. Source, target and identity are paired component maps. A composition triple (g,f,h) belongs to the composition graph exactly when all three are paired labels and both component triples occur in the fixed component composition graphs. This is an explicit finite formula with fixed second containers. The exact graph construction and unique pair coordinates imply typing, totality and uniqueness of composition. Source and target equations, identity laws and associativity follow componentwise. The same calculations prove the product of two represented functors is a represented functor.

For a finite interval [n], choose distinct labels l(i), i in Fin(n+1). The labels of its arrows are first pairs (l(i),l(j)) for i<=j. The source, target, and identity graphs are finite images of the appropriate finite index types, and the composition graph is the finite image of the chains i<=j<=k. Each arrow is determined by its endpoints. A monotone map of intervals gives an exact finite functor graph. Consequently its product with the identity of C acts on (x,i) and (f,(i,j)) by keeping the C-coordinate and applying that finite interval map to the indices. No evaluation at a variable second container is needed.

The projection C×D→C is defined by a fixed test of domain membership and first-pair decoding. A slice C→C×D at a vertex t uses the identity arrow at t as its constant arrow component. Their composite is the identity on C: for each label x, the pointwise composite graph holds at (x,z) exactly when x belongs to the domain and x=z. This proves the Comp2 section equation via the exact identity graph.

## Remaining obligations

1. Elaborate and kernel-check these new modules and all earlier uncompiled dependencies. The static checks cannot establish correctness of the Lean terms.
2. Instantiate the interval-map theorem with all the finite face and collapse maps of CylinderGeometry and prove the remaining face-coherence equations by comparing the exact graph fields. The section equation is drafted here, but no complete CylinderGeometry record has been assembled.
3. Prove two-simplex unique filling and three-simplex existence by the finite naturality/gluing argument. This is not implied by the existence of the cylinder categories or the monotone maps. Thus `HasCylinderGeometry` remains an outstanding hypothesis of `all_internal_functor_categories`.
4. Finish internal PA and the agreed internal Z2 axiom in the same model, higher-level preservation and the independent syntactic consistency theorem. No final consistency theorem for the expanded theory is established here.
5. Resolve the inherited frozen specification hash discrepancy against a trusted baseline before certification, and run the five locks and seven semantic audits of the final endpoint.

## Checkpoint

`lake exe cache get` then `bash scripts/check-concrete-cylinders.sh`, or the GitHub workflow **MLEST concrete cylinder checkpoint**. The script verifies existing source manifests, compiles the concrete-cylinder and conditional-category modules, checks theorem dependencies with `--trust=0` and runs paranoid checking. Its success marker explicitly does not certify fillers, full geometry, or the final theory. No Lean executable or Lake executable was available in the present runtime. No kernel check has been performed for this increment. The static delimiter, admission-token and shell syntax checks passed. They are not substitutes for Lean compilation.
