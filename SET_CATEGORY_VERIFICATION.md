# MLEST category of sets

`MLEST/SetCategory.lean` constructs a Lean category from a membership structure
with extensionality at levels 1 and 2, first finite-set representation, and
level-2 fixed-container comprehension.

An object is a level-2 set label. A morphism is an exact graph satisfying the
archive's `MapOn` predicate. The construction uses first-level Kuratowski
pairs and proves their coordinate and code uniqueness. It uses explicit
fixed-container formulas to represent the diagonal and relational
composition at level 2. Graph extensionality then gives the identity and
associativity laws.

The theorem `MLEST.CompositionArithmetic.exists_countable_level_two_set_category`
in `MLEST/SetCategoryModel.lean` uses the repaired `MLEST.ProofSoFar.model_exists`
to supply such a model unconditionally. The endpoint retains the full
countable two-level checkpoint, including first-language induction, first
powersets, and every original level-2 axiom.

## Reproduce the kernel checks

From the project directory, with Lean and Mathlib v4.36.0:

```sh
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.Encoding \
  Mathlib.ModelTheory.Ultraproducts Mathlib.Order.Filter.Ultrafilter.Basic \
  Mathlib.Data.Set.Countable Mathlib.Data.Finset.Sort Mathlib.Tactic.DeriveCountable \
  Mathlib.CategoryTheory.Category.Basic
lake build MLEST.SetCategoryModel Challenge MLEST
lake env lean --trust=0 AuditSetCategory.lean
lake env lean --trust=0 AuditSetCategoryModel.lean
lake env leanchecker-paranoid MLEST.SetCategoryModel
lake env lean --trust=0 AuditFinal.lean
```

The category construction, the repaired checkpoint, and the unconditional
category existence theorem each depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Scope

The category is external to the model. Each morphism is represented inside
the model, while the objects, morphisms and category laws are assembled as a
Mathlib category. The archive's further internal claims concern a single
`Category2` record, the global exact functor composition table, and the
expanded arithmetic and higher-level model. Those claims require separate
proofs.

The input archive's original `frozen.sha256` expects a different byte-level
hash for `MLEST/Specification.lean`. The original specification and
`Challenge.lean` are byte-for-byte identical to the uploaded files. A kernel
check against these files does not resolve the upstream hash mismatch.
