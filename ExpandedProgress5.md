# MLEST expanded construction: countable frame and unrestricted UC2 (UNVERIFIED)

This is an incremental source draft based on MLEST_Ordered_Shift_Expanded_UNVERIFIED.zip. Internal Z2 and first PA remain explicit requirements of ExpandedTheory. They are not assumed as metatheoretic facts about the final model: the consistency construction must realize them. No frozen axiom or existing mathematical Lean source is changed. All claims about new Lean theorems are claims about draft declarations and proof scripts, not compiled results.

## Mathematical advance

1. In the auxiliary shifted structure, add the graph of j at unused relation 0, and take a countable elementary substructure containing the entire integer-indexed stage sequence. Totality of j and its inverse are first-order assertions in the marked structure, hence the hull is closed under both directions. Restrict j to a bijection of the countable hull. All positive-index formulas retain their truth: marking changed only relation 0. The auxiliary marker is not an extra object-language MLEST axiom.
2. Transfer the parameter-free positive first-order laws of the ground arrays along the elementary embedding and then to the countable hull. Five structural laws are explicitly reified: nesting, stage nonemptiness, first extensionality, code extensionality, and reservoir containment. The stage at c_0 is a countable carrier A, and that at c_-1 is a countable carrier B contained in A. Restriction of j gives A ≃ B and preserves first membership.
3. Reify the exact assignment relation at tag 10 by its tuple projections. Transfer totality, uniqueness, injectivity, surjectivity and the reserved old-representative clause. If a belongs to A, let b(a) be the subset of B incident to its unique assigned code. The code-sort extensionality and containment laws prove b injective. Its range is the coded reservoir. Old representatives q in B satisfy b(q) = {x in B : x ∈_1 q}. Thus the data of ShiftFrame are constructed rather than assumed at the new intermediate endpoint.
4. Reify the auxiliary internal-finite predicate and the enumeration relation at tag 13. Ground finite subsets of stage carriers have first representatives; their finite first extensions are unchanged in all later stages. Both facts transfer as first-order assertions, NOT as external finiteness in the shifted structure. Every internally infinite code has a total injective enumeration by the index sort. If all incident labels are j-fixed, extensionality makes the code fixed. A moved stage index then contradicts enumeration injectivity unless the code is internally finite. Transfer of finite representation gives an old representative q, finite stability gives the same extension in the upper stage, and shifting that extension back fixes q by first extensionality. This discharges the precise FixedSubsetRep hypothesis used in ShiftCertification. The previously conditional UC2 lemma is then applied to the constructed frame.

## Added Lean modules

- CountableAuxiliaryShift.lean: countable elementary reduction with closure under j and j^-1; all positive-index sentence truth preserved.
- AuxiliaryStageLaws.lean: reifies and transfers the structural stage/code laws, extracts nested adjacent carriers and the first-membership isomorphism.
- AuxiliaryAssignment.lean: reifies the tuple-coded assignment laws, derives injective and reserved assignment, constructs ShiftFrame.
- AuxiliaryUC.lean: reifies finite representation/stability and the infinite enumeration laws, derives the fixed-subset condition and unrestricted UC2.

Principal intermediate endpoint: `MLEST.Reference.exists_countable_frame_with_uc2`. It is intended to have no extra mathematical hypotheses: existence of countable nonempty A,B and F : ShiftFrame A B with first and second extensionality and UCAt F.membership 2. This is not a theorem of expanded model existence: the following obligations remain. Its proof relies on all prior drafts, which have not been compiled.

## Remaining obligations

- Reify stage-relative first-language elementarity, finite representation, powersets and induction, giving InclusionClosure and UV2/UP2 as well as the complete first-stage theory.
- Reify the schema of auxiliary reservoir separation for every fixed-container formula, and the protected-witness matching schema. Transfer them to discharge AuxSeparation and ReservationLaws (including the unrepresented self-member clause). These are not consequences of the finite assignment laws alone.
- Reify and transfer the mixed composition-table test and its reservoir membership so the exact table exists at level 2. The ground arrays contain the tables but the transfer is not yet complete.
- Reserve the designated arithmetic domain and its operation graphs and transfer the full first PA and internal Z2 requirements. In particular, external powersets of arbitrary nonstandard number domains do not automatically satisfy full second-order induction: the designated number domain and the required induction scheme must be proved together. Keep Z2 as an explicit object-language requirement, as requested.
- Reify the complete expanded named laws for the higher-level preservation theorem, construct one final model, and prove the independent expanded-reference syntactic consistency endpoint.
- Compile and fix all source errors, then run final comparator, five locks and seven semantic audits. Resolve the inherited frozen manifest mismatch against a trusted specification baseline; do not silently re-freeze it.

## Verification boundary

Local runtime has no `lake` or `lean`; no new source was elaborated or kernel-checked. The static checks cover hashes, file preservation, absence of obvious admissions in the four new files, and shell syntax. A static scan is not an axiom dependency audit. `verify-expanded.sh` remains fail-closed. Historical verification of the base MLEST theorem is not evidence for this extension. The intended upper bound is still ZFC alone; it is not yet a completed expanded Lean consistency result.

Static file comparison: 63 previously present Lean files unchanged; only the intermediate audit driver changed. 1212 added Lean source lines.
