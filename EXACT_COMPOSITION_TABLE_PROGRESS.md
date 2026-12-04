# Exact composition table: continuation of the corrected checkpoint

**Status: new Lean proof drafts; not yet elaborated or kernel checked.**

Baseline: `MLEST_Set_Category_Verified-61001838a528474f80f089381930f7d0.zip`.
All 81 entries of its `verification/category-kernel/source.sha256` match. No baseline source or workflow has been modified. Its supplied build and paranoid-checker logs cover `MLEST.ProofSoFar.model_exists` and `MLEST.CompositionArithmetic.exists_countable_level_two_set_category`, not the new table. The separate comparator archive covers the original `MLEST.exists_model`. The older frozen manifest still disagrees with `MLEST/Specification.lean`; neither was changed.

## Mathematical argument

Write U and L for the two adjacent ground stages. The exact mixed table is already computed by `StageTableData.mixedTable` in `GroundMixedTable.lean`. The recursive ground construction reserves that table in the reservoir of U. To use this fact in the extracted model we need a first-order transfer, not an assumption that an external subset is represented.

`MixedTableSyntax.lean` implements a two-sorted query language and translates it into the existing positive auxiliary language. Upper quantifiers range over the stage selected by the later index, lower quantifiers over the earlier stage. First membership is relation 7. A lower element x belongs to the extension assigned to an upper label a precisely when there is a code s with `AuxAssign m i k a s` and `m 8 x s`. The compiler uses distinct upper/lower slots and reserves the tuple and code witnesses. Its correctness theorem is generic over embeddings of the two carriers and the existing assignment laws.

`MixedTableQuery.lean` explicitly encodes the existing category, functor, and pointwise-composition predicates without simplifying away their exactness or no-junk conditions. `tableQuery_correct` aims to identify its semantics with the original mixed table. No change has been made to the original `ExactTable` definition. The static macro expansion check finds only the intended free upper variable U0; semantic correctness must be checked by Lean.

`AuxiliaryCompositionTable.lean` encodes the reservoir assertion as a single finite formula with two stage parameters. For every ordered pair i < k and a lower-stage dummy label, there is a reservoir code s at stage k whose incidence on each upper label is equivalent to the mixed query. This law holds in the ground array because the exact mixed table was reserved. Transfer the finite formula using `CountableStageDiagram.transfer_schema` to the actual extracted diagram D. Thus there is a code s at stage 0 with

    D.m 8 z.val s <-> z ∈ D.frame.mixedTable

for all upper labels z. Since the shift preserves auxiliary relation 6, j(s) belongs to the reservoir of stage -1. The verified assignment-surjectivity theorem supplies an upper label Γ with `D.assigned Γ = j(s)`. Shift preservation of relation 8 yields

    z ∈₂ Γ <-> D.m 8 (j z.val) (j s)
            <-> D.m 8 z.val s
            <-> z ∈ D.frame.mixedTable
            <-> ∃ f g h, Triple1 m f g h z ∧ Comp2 m f g h.

The last equivalence is the existing `ShiftFrame.mixedTable_correct`. This argument uses the shifted *code* and does not require a new comprehension axiom or the existence of an external set in the model.

## New intended endpoints

- `MLEST.Reference.exists_countable_frame_with_composition_table`: all properties of the repaired two-level model, and `HasCompositionTable` on the same carrier.
- `MLEST.Reference.exists_countable_set_category_with_table`: also retains the external category constructed by the checked `levelTwoSetCategory` theorem.

No additional mathematical premises appear in these two theorem declarations. This is not a claim that the declarations already elaborate. In particular, the long finite-formula simplification proof may need splitting or adjustment after compilation. An exact global table is not itself a proof that a single internal `Category2` record for all categories exists, nor that all functor categories exist. Those require further internal graph/record construction proofs.

## First build of the new files

Use the additional workflow `MLEST exact composition table checkpoint`, or run:

```sh
lake exe cache get
bash scripts/check-exact-composition-table.sh
```

The script checks the baseline and new-source hashes, builds the new endpoint, checks axiom dependencies at trust 0, and invokes leanchecker-paranoid. It issues only a two-level checkpoint marker after those checks pass. It cannot certify the full expanded theory. The original frozen-hash discrepancy is separately recorded, not silently fixed.

Local checks: baseline hashes and new hashes match; new script passes bash syntax check; explicit query has only U0 free. Local build failed before elaboration because `lake` is unavailable. No new kernel run has occurred. Five locks and seven semantic audits for this new endpoint are not performed.

## Next remaining work

1. Compile these new modules against the corrected baseline and repair elaboration errors if any.
2. Prove the internal category record and functor-category claims (not merely the already checked external set category).
3. Transfer internal PA and full Z2 (retained as explicit axioms of the intended expansion).
4. Reify and preserve all additional axioms through higher-level assembly; produce the final independent reference-model and syntactic-consistency proofs.
5. Resolve frozen specification provenance, then perform the complete five-lock and seven-semantic-audit protocol on that endpoint.

The intended relative consistency bound remains ZFC, without additional large-cardinal hypotheses. This is an intermediate step, not a completed consistency theorem for the full expanded MLEST.
