# Expanded MLEST: conditional Uniformity and first-language induction

## Scope

Continues `MLEST_Fixed_Container_Transfer_UNVERIFIED.zip`. The intended theory still includes adjacent MLEST, all UV/UP/unrestricted UC axioms, L1 induction, first finite sets and powersets, fixed-container comprehension, the exact second-level composition table, first PA and internal Z2. Internal Z2 remains an explicit target axiom. No large-cardinal assumption has been added.

This milestone adds two Lean proof-draft modules. Neither they nor the accumulated new dependency chain have been compiled here. The theorem declarations below are attempted proofs, not kernel-certified facts.

## 1. Adjacent Uniformity

`MLEST/AuxiliaryUniformity.lean` addresses the `ReservationLaws` hypothesis in `ShiftCertification.lean`. The proof uses the protected matching already constructed in the ground arrays, rather than adding a further assumption to the extracted frame.

For a first-language unary formula p with parameters in the earlier carrier D_i, write p^+ for its parameterwise lift along the elementary inclusion into D_k (i < k). The native syntax of the two named-stage laws is defined using the existing StageQuery compiler. The parameter namespaces for the two stage indices and the shared literal parameters are disjoint; the underlying unary query reserves slot 0 and its bound variables occupy slots >= 4.

* `allUpLaw` asserts that if p holds of every element of the earlier stage, then p^+ holds of every element of the later stage. Its ground proof uses `Copy.all`, and `stage_all_up` is the transferred version. In particular, a first representative q of a definable class in the earlier stage remains a first representative of the lifted definition in the later stage.
* `matchingLaw` asserts that if a later-stage label a is assigned a code for the earlier-stage p-class and that class has no first representative, then p^+(a) holds. Its ground proof uses `ReservoirMatching.Result.protected_ok`, which tests every definition of the protected class. Its transferred version is `stage_match`.

Now take the actual shifted countable frame and let p be a first-language formula with uniform parameters. By `uniform_iff_fixed`, every literal parameter used by p is fixed by the shift, in the sense a = inc(j(a)). Write r for p with parameters mapped by j to the lower stage. Mapping r by inc gives p again, by `map_fixed` and the fixed-parameter condition. The earlier auxiliary class of p is precisely the lower-stage class defined by r (`first_auxClass`).

If the lower-stage class has a first representative q, the elementary-inclusion law implies that inc(q) represents the lifted formula in the upper stage. The shift is an isomorphism of the first-language structures, so j(inc(q)) and q represent the same class in the lower stage. First extensionality makes them equal. The reserved assignment makes the upper second representative equal to inc(q); therefore it is uniform.

If the class has no first representative and b(a) is that class, the protected matching law implies p(a) in the upper first-language structure. Transporting down along j gives j(a) in b(a), i.e. a is a second member of itself. Thus an unrepresented class cannot violate the conditional Uniformity axiom, whose antecedent includes non-self-membership.

The draft `frame_reservations` provides both clauses of `ReservationLaws`. `frame_uniformity2` invokes the prior conditional theorem. `frame_atLevel2` combines Ext2, Comp2, UniformAt2, UV2, UP2 and unrestricted UC2. `exists_countable_frame_all_level2` also records Ext1, first finite sets and powersets, and fixed-container comprehension in the same frame. No additional hypotheses appear in that attempted endpoint.

## 2. First-language induction

`MLEST/AuxiliaryInduction.lean` reifies the exact frozen `IndL1` scheme. It does not replace the defined natural objects by an externally standard natural-number domain.

The `renameFormula` compiler reserves slots below 32 for the induction skeleton and uses i+32 for the lexical binder of source variable i. Repeated binding of a name is handled by the lexical valuation update. `unaryAt_correct` relates a renamed occurrence to the original formula's unary satisfaction. The native `indSchema` uses the same predicates as `Specification.lean`: `Zero`, `Succ`, `Trans`, `Ord`, `NatObj` and `Sub`. Its induction premise and conclusion have exactly the original quantifier structure. In particular, `NatObj` includes the original minimum-element condition in `Ord`, not merely transitivity or a successor property.

The ground-stage `FiniteStage.induction` field proves every instance, with arbitrary parameters. The reified auxiliary law `inductionLaw` relativizes the whole instance to one named stage. Transfer to the countable diagram gives `stage_induction`, and the equality of first-membership relations gives `frame_ind1`. The proof does not use full-language induction, standardness of the auxiliary naturals, or the new internal Z2 requirement.

## 3. New attempted intermediate endpoint

`MLEST.Reference.exists_countable_frame_with_induction` asserts existence of a single countable nonempty frame with:

* Ext1 and all six axioms in `AtLevel ... 2`;
* original L1 induction;
* first finite sets and powersets;
* fixed-container comprehension.

It deliberately does NOT assert `HasCompositionTable`, `HasFirstPA`, `HasZ2`, the higher adjacent levels, or syntactic consistency. L1 induction is not by itself the PA or Z2 coding theorem.

## 4. Remaining proof obligations

1. Encode and transfer the mixed table as a first-order law and use the shift and reserved code to obtain the exact composition table in this same frame. The existing ground table and conditional mixed-table lemmas do not alone establish this final transfer.
2. Construct and transport the PA operation graphs and the internal two-sorted arithmetic structure, including every Z2 comprehension/induction instance. This is still a substantive construction: the current ground-array existence theorem uses empty extra seeds, and must be strengthened to include arithmetic data and its transferred correctness.
3. Reify the extra level-2 requirements for the higher-stage preservation theorem, assemble every membership level, and prove the independently specified syntactic consistency endpoint.
4. Compile and repair the entire unverified source chain before running five-lock and semantic audits. No assertion of kernel acceptance is made.
5. Resolve the inherited frozen-specification hash mismatch against an independently trusted baseline. Both the original specification bytes and its manifest are left unchanged.

## 5. Checks

The new modules are included in the intermediate driver and the `#print axioms` report. The final workflow remains deliberately fail-closed. `expanded-draft.sha256` covers both additions. Shell syntax and source-integrity checks pass. The build attempt exits 127 (`lake: command not found`); hence no kernel, five-lock, or semantic-audit PASS is produced for this extension. The inherited frozen manifest still fails for `MLEST/Specification.lean`.
