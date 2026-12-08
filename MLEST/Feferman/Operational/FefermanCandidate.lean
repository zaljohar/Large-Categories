import MLEST.Feferman.Operational.SetOperationsEndpoint

/-! Common-model candidate for the agreed *graded* Feferman programme.
The original theory, the new syntax schemas, and the mathematical
hypotheses of the categorical theorems remain separate. This file does
not assert the original ungraded programme, nor an internal object of
all finite-grade functions. The general small-limit hypotheses here are
formulated by their generating products and binary equalizers; the
all-coded-diagram characterization is a separate question. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def HasFreydLimitReduction (m : Membership A) : Prop :=
  ∀ (D B : CatFields A) (G : FunFields A) (t : Nat) (S : A),
    CatLaws m D → CatLaws m B → FunOn m D B G → LocallyIndexSmall m D t S →
    (∀ b, Ob m B b → ∃ r s, 2 ≤ r ∧ SolutionAt m D B G r b s ∧ IndexSmall m r s t S) →
    SmallProductComplete m D t S → SmallProductContinuous m D B G t S →
    BinaryEqualizerComplete m D → BinaryEqualizerContinuous m D B G →
    SmallFreydHypotheses m D B G t S

theorem has_freyd_limit_reduction (U : GraphModel m) : HasFreydLimitReduction m := by
  intro D B G t S LD LB HG LS Sol CP PP CE PE
  exact small_freyd_of_products_equalizers U LD LB HG LS Sol CP PP CE PE

theorem all_grade_freyd_limit_reduction (U : UnlimitedTheory m) :
    ∀ n : Nat, HasFreydLimitReduction (gradeView m n) :=
  fun n => has_freyd_limit_reduction (grade_view_model (of_unlimited U) n)

-- The Yoneda theorem is already present in the original MRPPT source.
-- The following proof makes its actual finite representation bounds
-- explicit for every operational grade view, without shifted uniformity.
def HasRepresentedYoneda (m : Membership A) : Prop :=
  ∀ (C : CatFields A) (c : A) (F : PData A), CatLaws m C → Ob m C c →
    PshLaw m C F → FinPRep m F →
    PRep m 3 (YonedaP m C c) ∧ PshLaw m C (YonedaP m C c) ∧
    (∀ x, F.fib c x → NatLaw m C (YonedaP m C c) F (yonedaN m C F c x) ∧
      FinNRep m (yonedaN m C F c x)) ∧
    (∀ t, NatLaw m C (YonedaP m C c) F t → FinNRep m t →
      ∃! x, F.fib c x ∧ t=yonedaN m C F c x)

theorem operational_yoneda_rep (U : GraphModel m) (C : CatFields A) (c : A) :
    PRep m 3 (YonedaP m C c) := by
  have H : ∃ p, ExactBin m 3 p (YonedaP m C c).fib := by
    apply graph_comprehend U.core (by decide)
    fo_def
  have K : ∃ q, ExactTer m 3 q (YonedaP m C c).act := by
    apply graph_comprehend U.core (by decide)
    fo_def
  obtain ⟨p,hp⟩ := H
  obtain ⟨q,hq⟩ := K
  exact ⟨p,q,hp,hq⟩

theorem operational_yonedaN_rep (U : GraphModel m) {C : CatFields A} {F : PData A}
    (H : FinPRep m F) (c x : A) : FinNRep m (yonedaN m C F c x) := by
  obtain ⟨k,hk,H⟩ := H
  obtain ⟨p,q,rfl⟩ := pread U.finite H
  refine ⟨k+1,by omega,?_⟩
  apply graph_comprehend U.core (by omega)
  fo_def

theorem has_represented_yoneda (U : GraphModel m) : HasRepresentedYoneda m := by
  intro C c F L hc HF RF
  exact ⟨operational_yoneda_rep U C c,yoneda_law L c,
    fun x hx => ⟨yonedaN_law L HF hx,operational_yonedaN_rep U RF c x⟩,
    fun t ht _ => yoneda_correspondence L HF hc t ht⟩

theorem all_grade_represented_yoneda (U : UnlimitedTheory m) :
    ∀ n : Nat, HasRepresentedYoneda (gradeView m n) :=
  fun n => has_represented_yoneda (grade_view_model (of_unlimited U) n)

-- Explicit finite signature construction is part of the endpoint, not
-- a premise that a code for the signature is already available.
def HasFiniteMixedSignatures (m : Membership A) : Prop :=
  ∀ (L : List (A × A)) (O : List (A × A × A)),
    (∀ s J J', (s,J) ∈ L → (s,J') ∈ L → J=J') →
    (∀ s I o, (s,I,o) ∈ O → ∃ J, (s,J) ∈ L ∧ OutputCoordinates m I J o) →
    (∀ s I o I' o', (s,I,o) ∈ O → (s,I',o') ∈ O → I=I' ∧ o=o') →
    ∃ sig ops, ExactBin m 2 sig (fun s J => (s,J) ∈ L) ∧
      ExactTer m 2 ops (fun s I o => (s,I,o) ∈ O) ∧ MixedSignature m sig ops

theorem all_grade_finite_mixed_signatures (U : UnlimitedTheory m) :
    ∀ n : Nat, HasFiniteMixedSignatures (gradeView m n) := by
  intro n L O H Htyped Hunique
  exact finite_mixed_signature (grade_view_model (of_unlimited U) n) L O H Htyped Hunique

-- Same-grade classifiers of ALL subsets of the common carrier cannot
-- have their evaluation graph at that grade. This is the precise
-- diagonal restriction already proved in Operations, not a claim to
-- have independently formalized Ernst's full impossibility theorem.
def HasDiagonalBoundary (m : Membership A) : Prop :=
  ∀ r, 2 ≤ r → ∀ P E : A,
    ¬ (∀ d : A, ∃ p, m r p P ∧ ∀ x, m r x d ↔ Bin m r E p x)

theorem diagonal_boundary (U : UnlimitedTheory m) : HasDiagonalBoundary m := by
  intro r hr P E H
  exact no_same_grade_classifier hr (U.2.1 r hr) P E H

-- The field inventory is intentionally explicit. The generic naturality
-- theorems kan_post_direct / kan_pre_direct are applicable at each grade
-- using unlimited and grade_view_model; they are separately audited.
structure FefermanCandidate (m : Membership A) : Prop where
  unlimited : UnlimitedTheory m
  selfCat : HasInternalCat m
  functorCatsTwo : HasAllInternalFunctorCategories m
  raisedCats : HasAllGradeCategories m
  raisedFunctors : ∀ n : Nat, HasAllRaisedFunctorCategories (gradeView m n)
  relationalCats : ∀ n : Nat, HasRelationalCategories (gradeView m n)
  fullSubcats : ∀ n : Nat, HasFullSubcategories (gradeView m n)
  relationalModels : ∀ n : Nat, HasRelationalModels (gradeView m n)
  mixedCats : ∀ n : Nat, HasMixedCategories (gradeView m n)
  mixedModels : ∀ n : Nat, HasMixedModels (gradeView m n)
  finiteSignatures : ∀ n : Nat, HasFiniteMixedSignatures (gradeView m n)
  setOperations : HasRaisedSetOperations m
  yoneda : ∀ n : Nat, HasRepresentedYoneda (gradeView m n)
  freyd : ∀ n : Nat, HasRepresentedFreyd (gradeView m n)
  freydGeneratingLimits : ∀ n : Nat, HasFreydLimitReduction (gradeView m n)
  leftKan : ∀ n : Nat, HasTailDirectedKan (gradeView m n)
  rightKan : ∀ n : Nat, HasTailRightKan (gradeView m n)
  diagonal : HasDiagonalBoundary m

-- The existential premise is discharged by the strengthened model
-- construction, not postulated as a hypothesis of this theorem.
-- Acceptance by Lean and the independent audits remain outstanding.
theorem feferman_candidate_model_exists :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanCandidate m := by
  obtain ⟨B,hB,m,U,hc,hf,hmrppt,hk,hg,ha,ht,hr,hfc,hfr,hrel,hfull,hmodels⟩ :=
    strengthened_model_with_relational_structures
  exact ⟨B,hB,m,{
    unlimited := U
    selfCat := hc
    functorCatsTwo := hf
    raisedCats := hg
    raisedFunctors := hfc
    relationalCats := hrel
    fullSubcats := hfull
    relationalModels := hmodels
    mixedCats := all_grade_mixed_categories U
    mixedModels := all_grade_mixed_models U
    finiteSignatures := all_grade_finite_mixed_signatures U
    setOperations := has_raised_set_operations U
    yoneda := all_grade_represented_yoneda U
    freyd := hfr
    freydGeneratingLimits := all_grade_freyd_limit_reduction U
    leftKan := ht
    rightKan := hr
    diagonal := diagonal_boundary U }⟩

end MLEST.Feferman.Operational
