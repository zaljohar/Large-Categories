# MRPPT verification checkpoint

The full MRPPT theorem remains open. The kernel-checked model endpoint in this
repository is `MLEST.MRPPT.expanded_model_with_mrppt_core`. It proves the
graded presheaf core on the original expanded model with the internal category
and all internal functor categories. The additional categorical results are
separately compiled and appear in `AuditMRPPTCoverage.lean`.

## Local checks

Run `bash scripts/check-mrppt-draft.sh` with the pinned Lean 4.36.0 toolchain
and Mathlib dependencies. It checks the frozen source hashes and updated MRPPT
manifest, builds the original library and all MRPPT modules, and checks the
declaration inventories and allowed axioms of two trust-zero audits.

The MRPPT draft repairs concern explicit record and graph rewrites, term and
tactic elaboration, conjunction handling in the level-bound proof, and the
proof of naturality of the exponential transition. The reifier still emits
ordinary frozen-language formulas and Lean checks the bound and interpretation.

## Replay scope

The export contains the dependency closures of
`MLEST.MRPPT.graded_presheaf_core_of_expanded` and
`MLEST.MRPPT.expanded_model_with_mrppt_core`. Its uncompressed SHA-256 is in
`core-export.sha256`. The local paranoid replays of `MLEST.MRPPT.Final` and the added leaf modules all exited zero. The module inventory is in `paranoid-status.tsv`. The con-leche, con-ron, NanoDa, and
lean4lean commands in the following example were run against the export.
NanoDa reported zero typechecker errors and one axiom-report pretty-printer
error. The per-process exit codes and raw messages are in this directory.

```bash
ulimit -s 65536
lake env leanchecker-paranoid MLEST.MRPPT.Final
lake env leanexport MLEST.MRPPT.Final -- \
  MLEST.MRPPT.graded_presheaf_core_of_expanded \
  MLEST.MRPPT.expanded_model_with_mrppt_core > /tmp/mrppt-core.ndjson
lake env con-leche --verified --jobs=2 /tmp/mrppt-core.ndjson
lake env con-ron --verified --jobs=2 /tmp/mrppt-core.ndjson
lake env nanoda_bin verification-mrppt/nanoda.json < /tmp/mrppt-core.ndjson
lake env lean4lean --import /tmp/mrppt-core.ndjson
```

Sandboxed Comparator accepted both core theorems against the separately
compiled `comparator/MRPPTCoreReference.lean`. This fixture uses the
component statements and lemmas and has no dependency on `MLEST.MRPPT.Final`.
The comparator script is `scripts/check-mrppt-comparator-core.sh`. The run
used the official Bubblewrap sandbox with the included compatibility wrapper,
which omits only the tmpfs mount for the absent `/run/user` directory. The
full-statement Comparator fixture and verdict are pending.

## Seven audit areas

| Area | Checked coverage and remaining work |
| --- | --- |
| Frozen base | Baseline SHA-256 verification and foundational dependency inventories. |
| Syntax and tuples | Frozen-language comprehension, representation readout, and exact tuple coding. |
| Category semantics | Represented external category, Yoneda, and pointwise characterization of monos on the same carrier. |
| Representation | Global stage codes and classification maps, exponential and dependent transition bounds, effective quotient codes, and represented predicate operations. |
| Graded universal properties | Exponential Hom, power and truth subobjects, and dependent slice Hom equivalences by common-stage equality. Substitution in the parameter is checked, as are represented exponential transfers in the input and output. Remaining work includes the full naturality proofs in all arguments and the simultaneous cofinal stage diagram with all slice evaluation and truth-classification equations. |
| Exactness and logic | Terminal, initial, product, equalizer, pullback, and tagged coproduct universal properties, image factorization, subobject predicates, quotient factorization, and predicate adjunctions, Frobenius, and both Beck–Chevalley equations. Pointwise surjections coequalize their kernel pair and are preserved by pullback. Remaining work includes coproduct stability and bundling the full pretopos and Heyting endpoints with finite-level preservation. |
| Dependencies and model | Trust-zero inventories and independent checker replay of the two core endpoints. The independent full specification and independent semantic certification are pending. |

These are local coverage results. There is no full `HasMRPPT` specification
or theorem in this checkpoint and no five-lock verdict on such a theorem.
