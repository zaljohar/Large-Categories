# MLEST expanded construction: ordered finite-support ultrapower (UNVERIFIED)

This is an incremental source draft, not a completed consistency proof. It is based on MLEST_Ground_Arrays_Expanded_UNVERIFIED.zip. The 59 pre-existing Lean files other than the intermediate audit driver are byte-for-byte unchanged. The audit driver is extended, not replaced. No base mathematical axiom is changed.

## Mathematical route

Choose a nonprincipal ultrafilter U on N. For a finite set s of integer coordinates, list s in increasing order and evaluate a predicate supported on s by nested U-quantifiers in that order. Adding irrelevant coordinates does not change the decision. The positive finite-support cylinders form a proper filter base: for finitely many, take the union of their supports, and use closure under conjunction of the iterated decisions. Extend to an ultrafilter F on N^Z. F agrees with the prescribed decisions on every finite-support predicate because the iterated decisions decide either the predicate or its complement. Coordinate translation preserves order, so it preserves these decisions. This does NOT assert translation invariance of F on all subsets of N^Z.

Given a nonempty relational structure A, take the ultrapower by F and its substructure of classes with finite-support representatives. This substructure is elementary: given a finite tuple of parameters with finite-support representatives, take the union of their supports. For any existential formula, choose a witness in A as a function of the tuple of parameter values where one exists, and a default value otherwise. The resulting witness representative has finite support. Los and Tarski-Vaught establish elementarity. Coordinate translation acts well-definedly on this substructure by finite-support decision invariance, with inverse given by the opposite translation. Los then gives preservation of all formulas. Constant representatives give the elementary embedding of the original structure, fixed pointwise by the shift. For an injection q:N -> A, the coordinate classes c_i=[v -> q(v(i))] are pairwise distinct. If q enumerates an increasing sequence, c_i precedes c_j for i<j: the nested nonprincipal quantifiers see v(j)>v(i) on a cofinite set at the inner quantifier. Translation by -1 sends c_i to c_(i-1).

The remaining array structure is represented by labels identifying old stage elements with their predecessor labels. The common set-code sort uses literal subsets of these labels, so extensionality is not merely equality up to a bijection. A single relational structure includes the sorts, stage membership, first membership, reservoir incidence, assignment, mixed table and infinite-set enumeration tests. Lists of atoms code relation tuples. The final new intermediate statement applies the generic ultrapower to this actual auxiliary structure, including stage-sort and stage-order assertions.

## Source modules (960 added lines)

- OrderedCylinder.lean: ordered iterated ultrafilter decisions, finite intersection property, ultrafilter extension, finite-support translation invariance, coordinate order.
- FiniteSupportShift.lean: finite-support elementary substructure, translation action, formula preservation, diagonal elementary embedding, shifted sequence and generic existence statement `MLEST.OrderedCylinder.exists_elementary_shift`.
- NestedLabels.lean: common labels, coherent stage inclusions, first membership and finite-extension stability.
- AuxiliaryArrays.lean: bundled ground arrays, extensional code sort, enumeration of infinite code subsets, binary relational presentation, `MLEST.Reference.GroundArrayData.exists_auxiliary_shift`.

All are uncompiled drafts. The proofs may have type, elaboration or mathematical errors. The intermediate audit driver includes the new endpoints. The final verification remains intentionally blocked.

## Outstanding obligations

1. Prove the auxiliary first-order reification and transfer of the full array assertions (including all definability/separation instances, reserved assignments, finite-extension stability, and table tests). Existence of an elementary shift does not by itself prove these statements or produce ShiftFrame.
2. The finite-support ultrapower need not be countable. For use of the existing countable enlargement results, expand by the shift graph, take a countable elementary substructure containing the countable stage sequence and required named parameters, and use elementarity of totality and inverse uniqueness to retain shift closure. Formalize this reduction and the reduct transfer.
3. The existing ground array theorem does not yet reserve the designated arithmetic domain and operation graphs. Add them and prove the full Z2 comprehension and induction transfer, as well as first PA. No claim that these obligations are discharged.
4. Extract and certify the exact simultaneous two-level model, then instantiate higher-level named preservation with the reified schemes. Supply the independent expanded reference theory and syntactic soundness endpoint.
5. Compile, resolve errors, perform all five locks and all seven semantic audits on the actual final endpoint.

## Integrity and execution

All expanded-draft.sha256 entries match. Shell scripts pass bash -n. Static scan of the four added files finds no sorry/admit or custom axiom declarations. This is not a kernel axiom dependency check.

An inherited mismatch was independently detected in frozen.sha256: it expects MLEST/Specification.lean SHA-256 fee5211b0338ee62a7a16a2b10f2cfdabc28d6d74b440abf68451c341a6c9543, while the actual file has ce344717bae23fe85614d2649d3f3324d77e9f14fb3f0fb0525198498ff4411b. The original user-uploaded Simple-double-extension-MLEST(1).zip has exactly this same mismatch, and the actual specification bytes match throughout. The expected and actual files have deliberately NOT been modified. The final gate now checks the inherited manifest rather than bypassing it. A trusted frozen baseline must be reconciled before certification. Challenge.lean matches frozen.sha256.

Local attempt: scripts/check-expanded-progress.sh checks the expanded manifest, then exits 127 (lake: command not found). No Lean kernel result. No expanded five-lock or seven-audit PASS. The intended upper bound remains ZFC, not a new large-cardinal assumption, but the full expanded consistency proof remains unestablished in Lean.
