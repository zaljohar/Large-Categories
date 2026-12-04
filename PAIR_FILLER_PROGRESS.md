# Represented two-simplex filler checkpoint (UNVERIFIED)

## Scope and endpoint

This edition extends `MLEST_Cylinder_Coherence_UNVERIFIED.zip`, retaining all earlier files unchanged. It adds a proof draft of `MLEST.CompositionArithmetic.InternalCat.ConcreteCylinderSystem.pair_filler_exists_unique`, exactly the pair field of `CylinderGeometry.Fillers`. It does not prove the triple field, `HasCylinderGeometry`, or the final expanded consistency theorem. The earlier verified two-level model and external set-category baseline are retained. The intervening category and table constructions remain unverified.

Given a concrete cylinder system, a coded target category B, and two compatible represented functors f,g : A×[1] → B, the draft supplies a unique represented w : A×[2] → B whose consecutive face restrictions are f and g. It does not assume a filler or a graph of an arbitrary external function. All new representations are finite fixed-container comprehension queries, with first-membership pairs.

## Mathematical argument

1. For a represented graph on a product axis, pulling back along a fixed finite label produces a represented base graph. Conversely, tagging a represented base graph and taking a finite union of tagged graphs assembles an exact total functional graph on a product carrier. Each query uses only fixed second-container positions. Exactness (including off-domain absence of graph entries) is retained.
2. Compatibility means the restrictions of the two input cylinder functors to the shared vertex give the same represented functor code. The graph composition equations imply agreement both on the middle objects and on the middle horizontal arrows.
3. Write F for f, G for g. In the 2-simplex, the object maps and the five short arrow tags come from F and G. The only missing tag is 0→2. For a base arrow a:x→y, its value is

       W(a,0→2) = G(a,0→1) ∘ F(id_x,0→1).

   Here G is expressed in its own local 0,1 coordinates. Its source at x,0 equals the target at x,1 of the first vertical arrow because the middle object maps agree. Thus the two factors are composable. The input source, source identity, the two arrow images, and the composite are all uniquely determined by the original exact graphs. A fixed-container formula represents this base map, and finite tagged assembly produces the two total candidate maps.
4. Source and target preservation for the long edge follow from the source of the first factor and target of the last factor. On the remaining arrows they follow from the original functors. Every vertex lies in an old face, so identity preservation is immediate from exact label equations.
5. For composition, the ten ordered triples of interval vertices consist of seven lying in a single old face and three genuinely mixed cases, (0,0,2), (0,1,2), (0,2,2). Use the following notation for a base composite h=g∘f, f:x→y, g:y→z:

       v_x = F(id_x,01), v_y = F(id_y,01)
       f_0 = F(f,00), f_m = F(f,11) = G(f,00), f_v = F(f,01)
       g_v = G(g,01), h_v = G(h,01), e_v = G(f,01), g_2 = G(g,11)

   Functoriality of F and G gives

       f_m∘v_x = f_v,  v_y∘f_0 = f_v,
       g_v∘f_m = h_v,  g_2∘e_v = h_v.

   The candidate's long values are H(h)=h_v∘v_x, H(g)=g_v∘v_y, H(f)=e_v∘v_x. Associativity yields g_v∘f_v=H(h), H(g)∘f_0=H(h), and g_2∘H(f)=H(h). These are precisely the three mixed cases. The two relational associativity lemmas explicitly obtain the needed composite from the target category's totality law and use its associativity law to identify it.
6. The four preservation laws and the two exact total maps give a FunLaws record. The pointwise composite equations on all labels, with exact graph typing off the domain, identify its two restrictions. Earlier `two_filler_unique` supplies uniqueness.

## New modules

- `InternalCylinderFillerGraphs.lean`: slice pullback, tag pushforward, finite union, assembly, exact MapOn.
- `InternalCylinderLongEdge.lean`: long-edge fixed query, compatibility and exact totality.
- `InternalCylinderPairCandidate.lean`: overlap-aware assembly, concrete two-simplex candidate.
- `InternalCylinderCandidateLaws.lean`: endpoint and identity preservation.
- `InternalCylinderPairComposition.lean`: relational associativity and complete two-simplex case split.
- `InternalCylinderPairFiller.lean`: exact restriction, existence and uniqueness endpoint.

## Verification and limitations

Run `lake exe cache get` and `bash scripts/check-pair-filler.sh` or the **MLEST pair filler checkpoint** workflow. The script checks the inherited checked baseline manifest, intervening source manifests, new source hashes, finite-map sanity checks, standard Lean build, trust=0 audit, paranoid checker, and permitted axiom dependencies. It issues only a pair-filler checkpoint marker and explicitly excludes expanded model certification. The original frozen-specification hash mismatch remains; no baseline hash or mathematical source has been overwritten.

Local Lean/Lake is unavailable. No new Lean declaration has been compiled or kernel checked. Proof drafts can contain elaboration or mathematical translation errors; a static scan and finite example tests cannot exclude them. No five-lock or seven-semantic-audit success is claimed. The Python test checked finite tag coverage and 21,600 composition equations in a noncommutative finite example, and found 648 instances distinguishing the required factor order from its reversal. These are sanity checks, not universal proofs.

## Next step

Construct the three-simplex filler: assemble the three consecutive one-simplex functors using the same finite tagged-map mechanism. For each non-adjacent tag i→j, compose the successive vertical identity images at the source followed by the last functor's arrow image; check functoriality using the same naturality-square and associativity identities. Prove the required restrictions to the two faces (012) and (123), and combine their existence with the pair theorem to discharge `HasCylinderGeometry`. This has not yet been formalized here. The internal PA/Z₂ and higher-level assembly, and final reference-syntax consistency bridge, remain outstanding. Internal Z₂ is retained as an explicit axiom of the target theory. The intended ZFC consistency upper bound is not yet a verified result.
