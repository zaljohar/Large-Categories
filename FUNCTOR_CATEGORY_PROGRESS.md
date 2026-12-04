# Internal functor categories: conditional assembly checkpoint

## Scope and verification boundary

This increment depends on the corrected `MLEST_Set_Category_Verified` baseline and the subsequent uncompiled exact-table and internal-Cat2 increments. It preserves all 208 files of `MLEST_Internal_Category_UNVERIFIED.zip` byte-for-byte. The source manifest for the corrected category-kernel baseline still passes. The inherited mismatch in `frozen.sha256` (Specification.lean) remains unresolved. No change to the frozen theory, `ExpandedTheory`, or internal Z2 requirement has been made.

The new source is an **uncompiled Lean proof draft**. The endpoint `all_internal_functor_categories` explicitly requires `HasCylinderGeometry m`; that is an outstanding construction obligation, not an axiom of the target MLEST theory. It would be incorrect to regard a clean axiom-dependency report for a conditional theorem as proof of the missing hypothesis. The previous exact-table and internal-Cat2 endpoints remain unverified as well. No final consistency or Feferman R2 certification is claimed.

## 1. New source and endpoints

* `MLEST/InternalFunctorCategoryRelations.lean`: `Between` uses the original `FunRecord` and `FunLaws`. The `between_rep`, `restriction_rep`, `vertical_rep` drafts produce exact collections from the fixed global table and the collection of all functors. They only test second membership against literal container parameters. The graph lemmas prove typing, uniqueness, and exactness, not just agreement on a subset of the domain.
* `MLEST/InternalCylinderGluing.lean`: explicit finite cylinder geometry, face agreement, unit equations and two/three-simplex fillers. `triangle_exists_unique`, `triangle_left_unit`, `triangle_right_unit`, `triangles_associative` derive the vertical composition laws. The associativity proof uses a single three-simplex and its four faces, not an assumed associativity law.
* `MLEST/InternalFunctorCategory.lean`: constructs a six-field category record. Its objects are precisely represented functors from A to B; its arrows are precisely represented cylinder functors from A×[1] to B; its endpoints, identities and composition satisfy the displayed exact equations. `CylinderGeometry.functor_category` is conditional on explicit geometry and filler data. `all_internal_functor_categories` and `internal_cat_endofunctor_category` are conditional on `HasCylinderGeometry`.
* `MLEST/InternalCylinderProducts.lean`: concrete exact product carrier and product-map constructions, with no geometry hypothesis; finite second-extension representations. These are initial lemmas toward discharging the geometry input.

There are 709 new lines of mathematical Lean source in these four files. They contain no deliberate admitted proofs or custom axiom declarations; no elaboration check has been possible.

## 2. The internal collection calculation

Fix categories A and B. Let C_r denote the cylinder A×[r] for r=1,2,3. Let s0,s1:A→C_1 be slices, p:C_1→A the projection, and e01,e12,e02:C_1→C_2 the edge inclusions. Let F(a,b) denote all exact represented functors with domain a and codomain b. With exact composition table Γ, define R(s,f,h) to mean h=f∘s (a triple in Γ).

The object set of [A,B] is F(A,B), its arrow set F(C_1,B), and its filler collection F(C_2,B). These are obtained by selecting fixed endpoints from the fixed all-functor collection. The source and target of a cylinder H are given by R(s0,H,F) and R(s1,H,G). The identity at F is R(p,F,H). A composition triple (G,F,H) belongs to the vertical composition graph exactly if there exists W in F(C_2,B) with R(e01,W,F), R(e12,W,G), R(e02,W,H). The formula checks membership in the fixed arrow/filler collections and fixed Γ. It does not test membership against a variable second container. The order of the triple in the category field is (g,f,h), unlike the functor table (f,g,h).

All these predicates have explicit finite named-variable formulas in the new source; pair/triple and record formulas use the reserved bound-variable slots of InternalCategoryCollections. The proof drafts do not use arbitrary external predicate comprehension.

## 3. Remaining concrete geometry: mathematical plan

This section explains how the missing geometry may be constructed; it is not a claim that it has been formalized or independently verified.

For each r=1,2,3, use distinct finite interval labels 0,...,r, with one arrow label (i,j) for each i≤j. All finite collections and finite relation graphs are representable by first-order equality disjunctions. First finite sets and first extensionality give unique ordered-pair labels. Choose distinct tags by using the finite von Neumann ordinals (one can separately prove their distinctness from first extensionality and the exact first finite-set property).

For a fixed source category A, define C_r objects as pairs (x,i) and arrows as pairs (f,(i,j)), with x an A-object, f an A-arrow and i≤j. Exact source, target, identity, and composition graphs are componentwise. Product carriers and product maps are drafted in InternalCylinderProducts. One must still formalize the product composition graph and all category laws, then build the actual face/projection/collapse functors and prove the displayed finite face equalities. These equations follow pointwise from the corresponding monotone maps between finite orders and the identity on A. Exactness and extensionality recover equality of the graph records.

### Fillers from composable cylinders

For each fixed pair or triple of adjacent cylinder functors H_i:C_1→B, assume their shared slices agree as represented functors. Write F_i for the slice functors. Let η_i(x) be the image under H_i of (id_x,0→1). Functoriality of H_i gives the equations

η_i(y) ∘ F_i(f) = F_{i+1}(f) ∘ η_i(x)

for every f:x→y in A. This is the naturality equation. For i<j define η_{ij}(x) to be the composite of the finite chain η_i(x),...,η_{j-1}(x), and put η_{ii}(x)=id_{F_i(x)}. The glued W has W(x,i)=F_i(x) and

W(f,i→j) = F_j(f) ∘ η_{ij}(x).

These graph predicates use the finitely many fixed graph fields of the H_i, the F_i, the source and target categories, and the interval labels. Finite case distinctions allow the repeated composition formula to be expanded explicitly. Fixed-container comprehension therefore supplies the candidate exact graph codes without a uniform evaluation graph. Totality, correct typing, and no-junk follow from the constituent exact maps and the fixed composition graph of B. Naturality and associativity in B give preservation of composition: for f:x→y and g:y→z and i≤j≤k, use η_{jk}(y)∘F_j(f)=F_k(f)∘η_{jk}(x) and η_{jk}(x)∘η_{ij}(x)=η_{ik}(x). Uniqueness follows because each arrow of C_r is generated by its horizontal arrows and consecutive vertical arrows; functoriality determines every remaining value. Exact graph extensionality then identifies the functor codes. This gives the intended two-simplex unique filler and three-simplex existence. The Lean proof of these concrete gluing statements and the equivalence with represented component natural transformations remains to be written.

### Why the conditional assembly uses genuine category laws

The endpoint of each edge restriction is forced by the shared vertex equations. A compatible pair has a unique two-simplex filler, so its long edge is the unique vertical composite. A constant cylinder H=F∘p has both endpoints F because p∘s_i=id. The two degeneracies [2]→[1] collapsing the first or last adjacent pair give the two unit laws. For three composable cylinder arrows, use a single three-simplex and its four faces 012,123,023,013. The two short composites are edges 02 and 13 by unique filling. Each parenthesized composite is the common edge 03; this proves associativity. Those deductions are the new conditional Lean drafts, not assumptions of category associativity.

## 4. Exact outstanding obligations

1. Compile and check the previous exact-table and Cat2 drafts and all new source.
2. Finish construction of the finite interval categories and the concrete category products and face maps; prove the finite geometry equations.
3. Formalize the filler calculation above (two-simplex uniqueness, three-simplex existence) and the correspondence between represented natural transformations and cylinder functors. Prove `HasCylinderGeometry` from the existing hypotheses; only then remove it from the conditional R2 endpoint.
4. Complete HasFirstPA and HasZ2 in the same model, higher-level preservation and final syntactic consistency. No change to the target or its intended ZFC upper bound.
5. Resolve the inherited frozen-specification integrity discrepancy against an independently trusted baseline, then perform the final five locks and seven semantic audits.

## 5. Running the checkpoint

    lake exe cache get
    bash scripts/check-functor-categories.sh

The new GitHub workflow is `MLEST conditional functor category checkpoint`. It checks the new source and dependency chain using native Lean, paranoid checking, and theorem dependency inspection. Its success marker explicitly says conditional checkpoint and cannot certify `HasCylinderGeometry` or expanded consistency. The new integrity manifest and shell syntax passed static checks; the Lean toolchain is absent locally. No new kernel or semantic audit has run here.
