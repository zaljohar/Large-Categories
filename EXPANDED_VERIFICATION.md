# Expanded MLEST verification

Lean 4.36.0 with the pinned Mathlib manifest built `MLEST.FinalExpandedSoundness`. The trust-zero type and axiom checks and paranoid replay passed. Each of the four endpoints depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Endpoint | Conclusion |
| --- | --- |
| `two_level_exists` | One countable nonempty carrier meeting the full two-level target |
| `expanded_model_exists` | One carrier meeting every adjacent-level axiom and the expanded arithmetic, comprehension and composition-table requirements |
| `expanded_model_with_categories` | The expanded model also has the coded category of categories and all the specified internal cylinder functor categories |
| `expanded_reference_consistent` | The declared reference calculus does not derive falsity |

## Five locks

| Lock | Result |
| --- | --- |
| 1. Comparator with pinned Mathlib | Blocked at Bubblewrap UID mapping in this workspace. A diagnostic run with Comparator's sandbox disabled accepted the expanded model theorem against a separately compiled copy of the uploaded target. |
| 2. Lean paranoid kernel | Passed for the final module |
| 3. con-leche | Passed in verified mode on the full four-endpoint export |
| 4. con-ron | Passed in verified mode on the same export |
| 5. NanoDa and lean4lean | Both passed on the same export. NanoDa reported an axiom pretty-printer diagnostic and zero typechecker errors. |

## Seven audit checks

The expanded archive supplied no independent expanded S1–S7 harness. All seven groups of local evidence below passed the Lean checks. Independent certification of the expanded presentation remains open.

| Check | Local evidence |
| --- | --- |
| S1 | Substitution and evaluation lemmas for the arithmetic and two-sorted table translations |
| S2 | Exact table and named arithmetic graph interpretations |
| S3 | Parameter-general fixed-container comprehension, preservation and decoding of the full expanded law set |
| S4 | One simultaneous model with all expanded requirements and categories |
| S5 | PA and internal Z2 schema decoding, including their induction instances |
| S6 | Standard transitive axioms only. The frozen originals match their recorded digests. The executable specification differs by the documented explicit imports and predicate rename only. The direct historical hash check of the executable specification still differs. |
| S7 | Model satisfaction, deduction soundness and nonderivability in the explicit expanded calculus |

`MLEST/CompositionArithmetic.lean`, the uploaded expanded semantic target, is unchanged. The repairs resolve elaboration, disambiguate expressions and reorganize dependencies so that the model and calculus can be checked independently of the cylinder construction.

## Reproduce

Run the following from this project with the pinned toolchain and its bundled checkers.

```sh
bash scripts/check-expanded-kernel.sh
bash scripts/check-expanded-semantics.sh
bash scripts/check-expanded-export.sh
sha256sum -c corrected-expanded-source.sha256
```

Fresh evidence is under `verification-expanded/`. The comparator fixture and the sandbox failure are documented in `verification-expanded/comparator/README.md`. The uploaded checksum lists and checkpoint reports record their respective historical artifacts.
