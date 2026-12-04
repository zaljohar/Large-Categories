# Extension status (not a verification certificate)

- The mathematical argument is `CompositionArithmeticProof.md`, Sections 1–8.
- `MLEST/CompositionArithmetic.lean` is a new exact semantic target for the composition and arithmetic extension. It includes a reified two-sorted Z₂ language, fixed-container syntax, category/functor records, and the exact table. The first-PA target uses first graph bijections and the full `NatObj` sort. First-order translation and model proofs for the extra schemes are described in the paper, not mechanized here.
- `MLEST/ShiftTransport.lean` contains basic conditional transport lemmas. It does not prove existence of the shift frame, the forcing calculations, UC for the shift model, or the full expanded model.
- `AuditCompositionArithmetic.lean` and the new workflow check only these draft modules. They are not a five-lock/seven-audit gate for the new target. The old comparator export and verification records are historical and apply only to the original theorem.
- No Lean executable is installed in the current runtime; the toolchain download attempt failed because the host could not be resolved. The new source was not elaborated or kernel checked. A new comparator specification and proof export are needed after completing formalization. Do not treat the new paper theorem as a kernel-green result.
- Original `MLEST/Specification.lean`, `Challenge.lean`, original proof modules, and existing verification artifacts have been preserved byte-for-byte. New files are not imported by the original root module, so the original build target has not been replaced.

## Intended theorem (mathematical, not a Lean theorem)

Con(ZFC) ⇒ Con(Adjacent MLEST + UV + UP + UC + L₁ induction + first finite-set/powerset closure + fixed-container comprehension at level 2 + exact global composition table at level 2 + designated internal Z₂ + first-natural PA interpretation).

The first and second arithmetic domains need not coincide. Full L₂ induction on the full first natural domain fails in this construction. No claim of full ZF interpretation, a same-level evaluation functor, or exact consistency strength is made.
