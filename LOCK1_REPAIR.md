# Expanded MLEST: Lock 1 repair (execution pending)

The three uploaded archive parts reconstruct a valid ZIP. Its recorded status shows a blocked sandboxed Comparator run (`bwrap: setting up uid map: Read-only file system`), and a separate earlier missing primitive (`semiOutParam`). The source-only archive agrees byte-for-byte with its corresponding entries in the full archive. The original comparator fixture targets `MLEST.Reference.FinalExpanded.expanded_model_exists`; its generated challenge and core solution exports are not included in either complete archive. The full four-endpoint export is included in the three-part archive, but is not a replacement for the missing challenge.

This patch changes no mathematical Lean files, no axiom allowlist, no frozen manifest, and no Comparator policy. It uses the original expanded fixture and explicit primitive inventory on both sides; it reconstructs the inputs in separate load paths from the pinned Mathlib and verified source. The original reference's placeholder is used only in its independent challenge export, never in the solution. It checks the original frozen specification and exact documented import/predicate-name compatibility normalization. The original archive's historical evidence is retained unchanged.

## GitHub

Extract the patch at the repository root, or use the supplied full source ZIP. Run **Actions → MLEST expanded Lock 1 (sandboxed Comparator) → Run workflow**. The workflow uses the official Lean 4.36.0 release and real Bubblewrap on an Ubuntu 22.04 VM (no job container). It stops if namespace setup is denied and never disables the sandbox. The artifact contains the actual Comparator logs, fresh input exports and hashes, and a PASS marker only on success. If the runner still blocks Bubblewrap, use a Linux VM/host that permits user and network namespaces; run the same script there with the pinned Lean/Mathlib toolchain and Bubblewrap installed.

Local command (after installing the pinned toolchain and dependencies):

```bash
lake exe cache get
bash scripts/check-expanded-lock1.sh
```

A genuine pass requires official `lake comparator --paranoid` exit zero, all six named checker acceptance messages, and no sandbox-disabled warning. Results go to `verification-expanded/lock1-rerun/`, not the historical status table. Do not manually set PASS.

## Scope and limitations

- This is a repair of the archived Lock 1 **model-existence comparator**, not a new independent challenge for the other three final endpoints. They have separate recorded kernel and external checker evidence. If your policy requires independent statement comparison for every endpoint, new independent fixtures are still required.
- All seven semantic audit groups have recorded local PASS, but the uploaded status explicitly marks their independent certification NOT_RUN. This patch does not claim to complete those independent audits.
- Actual execution of the new script is pending. Lean, Lake and Bubblewrap are unavailable in the present runtime; the GitHub download could not resolve DNS. The workflow and script were checked statically and the source digests checked; no fresh kernel or Comparator PASS was generated here.
