# Expanded MLEST — structural transfer and open formulas

Status: UNCOMPILED, NOT KERNEL VERIFIED. This is an incremental continuation of
`MLEST_Countable_Frame_UC2_UNVERIFIED.zip`. The target remains the existing
`ExpandedTheory` definition, with `HasFirstPA` and `HasZ2` as explicit additional
requirements. The original `MLEST/Specification.lean` is unchanged.

## New intermediate proof drafts

1. `MLEST/AuxiliaryInclusion.lean`: four auxiliary first-order laws for the
   existence and preservation of universal objects and first powersets. In
   the ground stages, existence is supplied by `FiniteStage.universal` and
   `GroundArrayData.powers`. Preservation is obtained by elementary transport
   of the first-language formulas `x ∈ v` and
   `x ∈ p ↔ ∀ y (y ∈ x → y ∈ a)` with literal parameters. The shared labels
   identify the old objects in the larger stage. Transfer of these laws to
   the countable shifted diagram supplies `inclusionClosure`, hence the
   previous conditional lemmas for UV2 and UP2 now have explicit proof drafts
   discharging their inclusion-closure premise.

2. `MLEST/AuxiliaryOpenFormula.lean`: a finite variable-name collector and
   universal closure. It proves a proposed equivalence of the universal
   closure of a formula with satisfaction under every valuation of the
   original open formula. Lexical binder overwrite is accounted for by an
   evaluation-agreement lemma. `transfer_open` upgrades the existing transfer
   of closed auxiliary laws to all open auxiliary formulas with no literal
   parameters. This is infrastructure, NOT the completed translation of
   arbitrary MLEST literal parameters or of fixed-container formulas.

3. `MLEST/AuxiliaryFiniteSets.lean`: transfer of two first-order laws about
   reservoir codes: there is an internally finite empty code, and an
   internally finite code admits single-label insertion. These hold in the
   ground arrays because any externally finite subset of a ground stage has
   a first representative and its extension belongs to that stage's reservoir.
   In the shifted model, externally induct on a specified finite list of
   elements; the transferred laws supply an internally finite code at each
   step. The already drafted `finiteRep` transfer then supplies a first
   representative of the exact list. There is no inference that all internally
   finite codes in the shifted model are externally finite.

   The new endpoint declaration `MLEST.Reference.exists_countable_structural_frame`
   combines first and second extensionality, UV2, UP2, unrestricted UC2, first
   finite sets and first powersets on one countable frame. It asserts neither
   comprehension nor the full theory, and it is an uncompiled proof draft.

## Mathematical argument for the fixed-point step

Let D_- be the smaller stage, D_+ the larger stage, i the inclusion and j the
membership isomorphism from D_+ onto D_-. For a universal v in D_-, elementarity
of inclusion implies i(v) is universal in D_+. By the isomorphism, j(i(v)) is
universal in D_-. First extensionality gives j(i(v))=v; the earlier reserved
assignment lemma gives uniformity of i(v). This proves UV2.

If a in D_+ is uniform, then a=i(j(a)). Let p be the first powerset of j(a) in
D_-. Elementarity of inclusion transfers the exact powerset statement to i(p)
and a in D_+. The isomorphism transfers it back to j(i(p)) and j(a). First
extensionality gives j(i(p))=p, so i(p) is uniform and is the first powerset of a.
This proves UP2. These arguments do not use external powerset closure of D_+.

## Remaining concrete proof obligations

* Reify arbitrary first-language formulas, including literal parameters, as
  bounded-stage auxiliary formulas, and prove their evaluation agreement.
* Add exact reservoir separation for fixed-container queries using the retained
  elementary hulls; prove the represented/fresh alternatives for the
  reservation scheme. These are necessary for CompAt and UniformAt, even though
  the earlier conditional lemmas already express the conclusions.
* Transfer all first-language induction instances; connect actual arithmetic
  witnesses and their full Z2 schema to the extracted frame. Merely transporting
  a hypothetical arithmetic structure is not a proof of existence.
* Reify and transfer the exact mixed composition-table predicate, not just
  existence of a code called a table.
* Translate the expanded laws into the named higher-level preservation
  mechanism, including a common tuple of arithmetic witnesses; complete the
  independent expanded reference theory and proof calculus soundness bridge.
* Resolve inherited frozen-specification hash mismatch against a trusted
  baseline, compile, fix errors, then run the five locks and seven audits.

## Verification evidence

The added modules are draft proofs. The intermediate driver has been extended
to compile them and print their axiom dependencies. No final PASS marker is
issued by the expanded verification script. An actual local invocation of
`bash scripts/check-expanded-progress.sh` reached `lake build MLEST` and failed
with exit 127 (`lake: command not found`). The original frozen specification
hash still fails, while `Challenge.lean` matches. No manifest has been silently
updated to accept the inherited discrepancy. The new draft manifest covers
all added modules. Earlier base verification evidence is not evidence for the
expanded target.
