import MLEST.Feferman.Operational.AlgebraicClosedFormulas
import MLEST.Feferman.ReferenceConsistency

/-! The target is unchanged: a common membership-raised model. These
are additive semantic bridge fields, not new axioms. In particular the
Freyd limit hypothesis quantifies over all finite cone grades, while
Kan uses grade-relative colimits. This endpoint requires compilation
and independent statement/semantic review before it can be certified. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
open AlgebraicTranslation
variable {A : Type} {m : Membership A}

def HasGenuineSmallFreydBridge (m : Membership A) : Prop :=
  ∀ (C B : CatFields A) (G : FunFields A) (t : Nat) (S : A),
    CatLaws m C → CatLaws m B → FunOn m C B G → ParallelShapeSmall m t S →
    GenuineSmallComplete m C t S → GenuineSmallContinuous m C B G t S →
    LocallyIndexSmall m C t S →
    (∀ b, Ob m B b → ∃ r s, 2 ≤ r ∧ SolutionAt m C B G r b s ∧ IndexSmall m r s t S) →
      SmallFreydHypotheses m C B G t S

theorem has_genuine_small_freyd_bridge (U : GraphModel m) : HasGenuineSmallFreydBridge m := by
  intro C B G t S LC LB HG Size Complete Continuous LS Sol
  exact general_small_limits_to_freyd U LC LB HG Size Complete Continuous LS Sol

def HasClosedAlgebraicModels (m : Membership A) : Prop :=
  ∀ sig ops, MixedSignature m sig ops → ∀ p : AlgFormula A, p.free=[] → FormulaWellFormed m sig ops p →
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => MixedObject m sig ops x ∧
        ∃ X R, Pair1 m X R x ∧ SentenceHolds m X R p) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f ∧
        (∃ X R, Pair1 m X R x ∧ SentenceHolds m X R p) ∧
        (∃ X R, Pair1 m X R y ∧ SentenceHolds m X R p))

theorem has_closed_algebraic_models (U : GraphModel m) : HasClosedAlgebraicModels m := by
  intro sig ops S p hc hw
  exact closed_algebraic_models U S p hc hw

def HasOrdinaryAlgebraicSemantics (m : Membership A) : Prop :=
  (∀ sig ops X R, MixedSignature m sig ops → MixedValid m sig ops X R →
    ∀ e : Nat → A, (∀ i, m 2 (e i) X) → ∀ t : AlgTerm A, TermWellFormed m sig ops t →
      ∃ y, m 2 y X ∧ termValue m R e t y ∧ (∀ z, termValue m R e t z → z=y)) ∧
  (∀ X R : Term A, ∀ env : Nat → Term A, ∀ n (p : AlgFormula A),
    Before n X → Before n R → (∀ i, Before n (env i)) → ∀ e : Nat → A,
      (ordinaryCompile X R env n p).belowLevel 3 ∧
      ((ordinaryCompile X R env n p).eval m e ↔
        p.realize m (X.eval e) (R.eval e) (fun i => (env i).eval e)))

theorem has_ordinary_algebraic_semantics (U : GraphModel m) : HasOrdinaryAlgebraicSemantics m := by
  constructor
  · intro sig ops X R S V e E t W
    exact term_total_unique U S V e E t W
  · intro X R env n p hX hR H e
    exact ⟨ordinaryCompile_below X R env n p,ordinaryCompile_correct X R env n p hX hR H e⟩

structure FefermanSemanticCandidate (m : Membership A) : Prop where
  previous : FefermanDiagramCandidate m
  generalFreyd : ∀ n : Nat, HasGenuineSmallFreydBridge (gradeView m n)
  ordinaryAlgebraic : ∀ n : Nat, HasOrdinaryAlgebraicSemantics (gradeView m n)
  closedModelCats : ∀ n : Nat, HasClosedAlgebraicModels (gradeView m n)

theorem feferman_semantic_candidate_model_exists :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanSemanticCandidate m := by
  obtain ⟨B,hB,m,H⟩ := feferman_diagram_candidate_model_exists
  letI : Nonempty B := hB
  have U := of_unlimited H.previous.previous.unlimited
  exact ⟨B,hB,m,H,fun n => has_genuine_small_freyd_bridge (grade_view_model U n),
    fun n => has_ordinary_algebraic_semantics (grade_view_model U n),
    fun n => has_closed_algebraic_models (grade_view_model U n)⟩

-- Syntactic consistency is the existing checked membership-language
-- result. A formal ZFC derivability reduction is NOT asserted by this
-- conjunction; that requires a separately encoded ZFC metatheory.
theorem feferman_semantic_candidate_and_consistency :
    (∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanSemanticCandidate m) ∧
      UnlimitedReferenceConsistent :=
  ⟨feferman_semantic_candidate_model_exists,unlimited_reference_consistent⟩

end MLEST.Feferman.Operational
