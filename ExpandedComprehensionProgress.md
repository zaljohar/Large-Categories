# Expanded MLEST: fixed-container comprehension milestone

## Scope and status

Continues `MLEST_Structural_Transfer_UNVERIFIED.zip`. The intended target is unchanged: full adjacent MLEST with UV, UP, unrestricted UC and L1 induction, first finite sets and powersets, exact composition table at level 2, fixed-container comprehension, first PA and internal Z2. Internal Z2 remains an explicit target requirement, as requested. No final model or consistency theorem is claimed.

Three new Lean modules (602 lines) are proof drafts. `lake` is not installed in this runtime, so none of the new declarations is claimed to elaborate or pass the kernel. Earlier uncompiled dependencies also remain unverified. The mathematical plan below is separate from that verification status.

## 1. Parameter abstraction and universal transfer

`MLEST/AuxiliarySchema.lean` embeds object-variable names i into 2i and literal parameter names p into 2 tag(p)+1, where tag is injective into Nat. Every lexical quantifier updates an even slot only. The independent choices of even and odd valuations recover arbitrary original variable and parameter assignments. The draft `CountableStageDiagram.transfer_schema` then uses the previous parameter-free universal transfer theorem to transfer schemas in the positive auxiliary relations. The proof applies to each finite formula separately, not to an external truth predicate or arbitrary predicate variable.

## 2. A common fixed-container query compiler

`MLEST/AuxiliaryQuery.lean` gives a single translation into the elementary hull and the auxiliary stage presentation. Each original parameter has two literal input slots: a label and a set code. The compiler replaces first-membership atoms by the corresponding first-relation test, and second-membership atoms whose container is a literal by incidence in that fixed code. Quantifiers range over labels at the selected stage. Each bound variable i is assigned slot i+4, so the query argument (slot 0) and collection witness (slot 1) are never captured, including when the original source uses repeated lexical binders. The draft `compile_correct` establishes the evaluation correspondence under the explicit atomic and domain correspondences. Its hypothesis is `FixedContainerFormula`, not the full unrestricted two-membership language.

## 3. Reservoir separation and transfer

`MLEST/AuxiliarySeparation.lean` first uses the actual retained two-sorted elementary reservoir hull. Every label is in the hull, and supplied container codes are in it by hypothesis. The full two-sorted ambient structure has the subset specified by the compiled query, by Separation in the metatheory. By elementarity, the hull contains the subset. Because every label is retained, the represented subset is exactly the desired external subset of the ground stage, not just an approximation.

For a finite parameter type, `sepLaw` is an auxiliary first-order formula. It states that, when the stage and every literal label/code input are of the appropriate sorts, there is a reservoir code whose incidence on that stage is exactly the compiled query. `ground_sepLaw` proves the universal law using the ground hull. `lower_query_separation` transfers it using `transfer_schema` and decodes it on the countable lower stage.

Every actual input formula can be recoded using the finite set of its literal parameters, with a default element to make the recoding type nonempty. On the extracted frame, send each label input a to j(a) and each code input a to assigned(a). The lower-stage query is then precisely the earlier `ShiftFrame.auxEval` computation. The lower reservoir code is represented by the existing onto assignment from the upper stage. This discharges `ShiftFrame.AuxSeparation` in the draft, yielding both `frame_fixedComp` and `frame_comp2` by the previous conditional certification lemmas.

## 4. Endpoint added (draft)

`MLEST.Reference.exists_countable_frame_with_fixedComp` is intended to give one countable frame satisfying both Extensionalities, UV2, UP2, unrestricted UC2, first finite sets, first powersets, fixed-container comprehension and ordinary L1-to-level-2 comprehension. It has no new external construction hypothesis in the statement. It is not `ExpandedModelExists` or a proof of syntactic consistency.

## 5. Outstanding obligations

* Adjacent conditional Uniformity: reify and transfer the old-representative and unrepresented-class matching laws (`ReservationLaws`). The shift-fixed parameter argument must still be connected to the extracted frame. This milestone does not discharge that obligation.
* First-language induction, arithmetic coding (PA and internal Z2), and the exact composition-table transfer, in the same frame.
* Explicit named-law translations for the higher-level preservation theorem, and independent expanded reference soundness and consistency.
* Compile every draft module, repair errors, then execute the five locks and seven semantic audits. Static inspection does not establish that Lean accepts the source.
* Inherited frozen manifest mismatch: `MLEST/Specification.lean` remains byte-for-byte unchanged, but its actual SHA-256 is `ce344717bae23fe85614d2649d3f3324d77e9f14fb3f0fb0525198498ff4411b`, whereas `frozen.sha256` expects `fee5211b0338ee62a7a16a2b10f2cfdabc28d6d74b440abf68451c341a6c9543`. Do not silently re-freeze. Establish a trusted baseline first.

## 6. Verification infrastructure

The intermediate workflow now builds the three modules and checks axiom dependencies for their principal theorems. The final gate still fails closed. `expanded-draft.sha256` includes the new modules. Neither the frozen specification nor previous Lean source files were altered. The previous base proof evidence cannot certify the expanded theory.
