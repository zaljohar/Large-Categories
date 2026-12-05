# Verified MRPPT development

The combined theorem is `MLEST.MRPPT.expanded_model_with_complete_mrppt` in
`MLEST/MRPPT/Complete.lean`. It retains the original expanded theory,
self-containing Cat₂, and internal functor categories on one carrier. The
companion theorem `MLEST.MRPPT.complete_mrppt_of_expanded` gives the
specification for any expanded model.

The incoming source-completion candidate needed elaboration repairs.
The repairs make substitutions explicit, resolve projection types and
cofinal bounds, restore the truncated `pdef_zero` field, and normalize the
checked splice evaluation with a focused simplifier. The frozen baseline and
the earlier verified checkpoint sources match their original manifests.

Current verification evidence lives in `verification-mrppt-complete/`.
`STATUS.tsv` records the checker outcomes. `SEMANTIC_AUDIT.md` explains the
seven local review areas and the scope of the independent kernel replays.
Earlier verification directories document their original targets.

## Reproduce

Run with the pinned Lean and Mathlib checkout.

```bash
bash scripts/check-mrppt-complete.sh --replay-kernels
bash scripts/check-mrppt-complete-semantics.sh
bash scripts/check-mrppt-comparator-complete.sh
```

Comparator needs real Bubblewrap. In a sandbox where `/run/user` is absent
and the root is read-only, the repository's compatibility wrapper skips only
the tmpfs mount at that missing location and retains Bubblewrap isolation.

```bash
COMPARATOR_BWRAP="$PWD/verification-mrppt/comparator/bwrap-existing-mounts.sh" \
  bash scripts/check-mrppt-comparator-complete.sh
```

The archive contains the gzip-compressed full export. Its uncompressed digest
is recorded in `verification-mrppt-complete/full-export.sha256`.
