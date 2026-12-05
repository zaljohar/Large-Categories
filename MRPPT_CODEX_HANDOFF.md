# Membership-Raised Presheaf Pseudo-Topos — uncompiled Lean development

## Status and baseline

This archive is a full copy of the user's `Large-Categories-main(1).zip`
(baseline commit recorded in the source ZIP: `f1a1b3934da454e9e699639ed50336b2768107e8`),
with an additive development under `MLEST/MRPPT/`, an audit file, this handoff,
and an initial build script. The original files, the original frozen axioms,
original Comparator fixture and old verification workflow are unchanged.

**The new code is a proof draft, not a compiled or verified theorem.** Lean
4.36.0 and Mathlib were not available in the drafting environment; network
access to obtain the pinned toolchain was unavailable. Proof scripts, the
`fo_def` elaborator, and endpoint declarations all require compilation and
repair. No `sorry`, `admit`, or new axiom declarations have intentionally
been inserted. Absence of those strings is not evidence of compilation.
Existing verification records concern the original model only.

## Exact mathematical target

Fix a model of the existing `ExpandedTheory m` on a single carrier `A`, and
any `C : CatFields A` satisfying the existing `CatLaws m C`. In particular use
the already verified self-containing Cat2 from `HasInternalCat m`.

A presheaf is a fiber relation on pairs (object, value), and an action
relation on triples (arrow, input, output), with exact finite-membership
representations. A transformation is an exact finite-membership represented
ternary relation satisfying totality, typing, uniqueness and naturality.
For any finite first-order definability level, the relevant global relations
are encoded by first-membership tuples and comprehension at the next level.
Conversely every exact finite-level graph code is read by a finite-language
formula. Equality of presheaves and arrows is equality of semantic actions,
not arbitrary equality of different-level graph labels. This is an external
category of represented readouts; it is not a single internal code for all
levels.

The main new construction is a coherent system of canonical codes of
restrictions of finite-level natural transformation graphs. In the draft,
a section is a stable relation R(z,v,a,b) on Y_c x F x G. A generating graph
at level k is read using membership k. Its restriction along u:c->d is
represented by an EXACT graph at k+1. All stage fibers collect exactly these
restriction action codes, without assuming closure under same-level
precomposition. Restricting again amounts to composing the stored arrow.
This is equivalent to the restriction-record quotient construction in the
mathematical proof: exact action codes replace the equivalence-class codes.
There is no extra comprehension axiom and no replacement of underlying labels
by elements of a larger universe.

For F,G represented at level k, the stage's two global presheaf graphs are
represented at k+2. Functionality and totality select the exponential stage.
Relations into a singleton select power predicates. Dependent products are
selected from B x the relation classifier by the exact pullback domain guard
and the section equation. Each actual family to be classified has a single
finite global graph witness, not a separate unrelated witness for each x.

The exact full target is a category P of all these finitely represented
presheaves, ordinary pretopos/Heyting structure and directed systems of
exponentials, powers, truth objects, and dependent products. The latter
must satisfy the following natural bijections, using common-stage equality:

* Hom(X x F,G) = colim_k Hom(X,H_k(F,G)).
* Sub(X x F) = colim_k Hom(X,P_k(F)).
* Sub(X) = colim_k Hom(X,Omega_k), with compatible truth maps.
* Hom_{P/A}(f* q,g) = colim_k Hom_{P/B}(q,Pi_{f,k}(g)).

Each family is cofinal over k large enough for its fixed inputs. The
transition maps must be represented, natural, injective, preserve actions,
and obey identities/composition. A classifying map is unique at its chosen
stage, and any two maps giving the same action become equal after raising to
a common stage. Do not replace these statements with a restricted theorem
that only handles uniform objects, finite fibers, or slice-admissible maps.
Ordinary same-stage cartesian closedness is neither the target nor claimed.

## Files and theorems

| Module | New proof scripts |
|---|---|
| FirstOrder | DefAt, genuine comprehension, raising, tuple readout/uniqueness, checked reification tactic |
| Presheaves | CatFields reading, presheaf and naturality laws, exact global representation, products, Yoneda correspondence |
| GradedSections | canonical restriction-action stage, closure under restriction, stage representation, classification, uniqueness |
| Correspondences | finite representation of classifier/evaluation/transition, transition laws, common-stage criterion, graded stable-family classification |
| Applications | functional stage, evaluation, exponential classification and common-stage equality, power classification via singleton |
| Dependent | dependent section stage, exact guard, representation, currying and same-stage uniqueness |
| Quotients | effective quotient construction, kernel, projection, natural factorization and finite representation |
| Category | ordinary external category, actual common-stage quotient equivalence for stable families |
| Final | `graded_presheaf_core_of_expanded` and `expanded_model_with_mrppt_core` |

The endpoint **HasGradedPresheafCore** deliberately asserts the graded
stable-family, exponential, and power classification results, not the entire
MRPPT specification. The final proof is written to retain the old expanded
model, self-containing category and all internal functor categories on the
same carrier. It is not acceptable to report the full MRPPT theorem as green
merely because this core endpoint compiles.

## Remaining completion obligations (not yet discharged in Lean)

The following parts of the mathematical target require further formalization,
not just syntax repairs. The development is substantial but is not yet a
complete formalization of the full presheaf pseudo-topos theorem.

1. Finish the ordinary finite-limit, finite-coproduct, image/regularity and
   Heyting logic layer in `presheafCategory`. The product law, effective
   quotient laws and category exist as draft declarations. Add terminal and
   product universal properties, equalizers and pullbacks, initial object,
   tagged disjoint coproducts and their universal/stability laws, image
   factorization and stable regular epis, correspondence between subobjects
   and stable predicates (use Yoneda for pointwise injectivity of monos).
   For stable predicates S,T of F, implication at c is
   `forall (u:d->c), F(u)(x) in S(d) -> F(u)(x) in T(d)`.
   Existential image is pointwise; universal along alpha:F->G at y in G(c)
   tests all u:d->c and x in F(d) with alpha_d(x)=G(u)(y). Prove both adjoints,
   Beck-Chevalley and Frobenius, and finite representation of those formulas.
   Add preservation under inclusion of finite definability stages. The
   quotient laws already supply the effective-equivalence-relation argument;
   combine with the rest to obtain an actual pretopos theorem.
2. Specialize `gradedFamilyEquiv` and `exp_common_stage` to an explicit
   exponential Hom equivalence and prove naturality in all three arguments.
   Precomposition in X uses composition; pre/postcomposition in F,G sends
   R(z,v,a,b) to the corresponding composed action, represented at a
   sufficient higher level. Prove transition representation for the filtered
   functional stage, and evaluation coherence as a morphism equation.
3. Define the power membership subpresheaf as the evaluated predicate at
   the identity, prove its pullback property, then build the direct-limit
   Sub equivalence and naturality. Define Omega_k=P_k(1) and the maximal-sieve
   truth map, represent it and check its transition coherence. This is the
   graded subobject classifier, not an ordinary same-level classifier.
4. Complete the dependent-product transition and common-stage quotient
   equivalence in slices. DepP, dep_law, dep_rep, graded_dependent and
   dep_unique supply the section construction and stage factorization.
   Send [b,s] to [b,s'] with the same decoded section action at the higher
   stage. Use action equality to preserve DepGood. Show the projection and
   evaluation preserve the base and that every map over B evaluates to an
   admissible pullback section; convert the explicit DepFamily guard into
   the ordinary slice Hom statement. Prove all coherence and naturality.
5. State one independent full `HasMRPPT` specification containing these
   exact endpoints, including simultaneous realization on the original
   expanded model and applicability to Cat2. Add explicit finite-language
   equivalence and representation-level bounds where necessary. A Lean
   Category instance or an external quotient by itself does not certify
   internal graph representation; preserve the representation witnesses.

## Codex procedure

1. Open this full archive as the repository. Keep the pinned
   `lean-toolchain` and `lake-manifest.json`. Verify the original frozen
   sources with `sha256sum -c corrected-expanded-source.sha256`.
2. Run `lake exe cache get`, then `lake build MLEST.MRPPT.FirstOrder`.
   Debug the small syntax reifier first. It must emit an actual
   `MLEST.Formula A`, a checked `belowLevel` proof, and a checked satisfaction
   equivalence. Replace fragile metaprogramming with explicit templates or a
   checked compiler if necessary; NEVER introduce blanket semantic
   comprehension or axiomatize the reifier's correctness. In particular
   the formulas must use only carrier quantifiers, membership at finite
   indices, and equality of carrier labels. Treat all tactic scripts as
   untested. Check the explicit CatLaws projections, dependent rewriting,
   tuple coordinate orientations and theorem elaboration in dependency order.
3. Build the other modules in order shown above. Complete the five items
   above as source, and create the full endpoint. Do not rename a partial
   result as the completed theorem or weaken its assumptions/quantifiers.
4. Run the initial build/audit `bash scripts/check-mrppt-draft.sh` after
   intentionally regenerating `mrppt-draft-source.sha256` for the repaired
   sources. Record what changed; the draft hashes are not intended to freeze
   uncompiled errors. Require a successful `lake build`, trust-zero axiom
   report, no unresolved proofs, and only the repository's permitted Lean
   foundational axioms (propext, Classical.choice, Quot.sound).
5. Preserve all existing verification. Extend the five-lock verification
   to the NEW endpoints (standard kernel, sandboxed Comparator with a
   separately written and compiled full statement fixture, paranoid replay,
   con-leche, con-ron, NanoDa/lean4lean as in the repository's five-lock
   organization). Do not reuse the old model-existence comparator pass as
   evidence for the new endpoint. Adapt the existing export scripts and
   toolchain to replay the new proof. Record exact endpoint coverage.
6. Add a new seven-part semantic audit: (i) frozen base/no extra axioms,
   (ii) exact syntax/reification/tuple coding, (iii) full category and
   presheaf laws including same-carrier semantics, (iv) simultaneous
   representation/closure at finite levels, (v) exponential/power/slice
   universal properties and all directed-system coherence/naturality,
   (vi) exactness/logic and endpoint fidelity, (vii) dependencies and
   independently replayed consistency/model endpoint. Independent semantic
   certification is distinct from local checks. Never write a PASS file
   without actually running the checks.
7. Return one complete corrected repository and its actual evidence, with a
   clear description of whether the full target is proved. The mathematical
   architecture is not to be redesigned by adding axioms, excluding large
   presheaves, or moving to a different carrier.
