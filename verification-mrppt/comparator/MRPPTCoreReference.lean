import MLEST.MRPPT.Applications
import MLEST.FinalExpandedModel

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded

/-- Expected statement of the currently implemented core. This reference
imports the component lemmas and frozen model, and does not import the
module containing the solution endpoints. -/
def HasGradedPresheafCore {A : Type} (m : Membership A) : Prop :=
  ∀ site : CatFields A, CatLaws m site →
  ∀ X F G : PData A, PshLaw m site X →
  FinPRep m X → FinPRep m F → FinPRep m G →
  (∀ R, FamilyLaw m site X F G R → FinRRep m R →
    ∃ k, 2 ≤ k ∧ ∃ classifying,
      NatLaw m site X (Stage m site F G k) classifying ∧ FinNRep m classifying ∧
      Evaluate m site k classifying = R ∧
      ∀ other, NatLaw m site X (Stage m site F G k) other →
        Evaluate m site k other = R → other = classifying) ∧
  (∀ R, NatLaw m site (ProdP m X F) G R → FinNRep m R →
    ∃ k, 2 ≤ k ∧ ∃ classifying,
      NatLaw m site X (ExpP m site F G k) classifying ∧ FinNRep m classifying ∧
      Evaluate m site k classifying = FamilyOf m R ∧
      ∀ other, NatLaw m site X (ExpP m site F G k) other →
        Evaluate m site k other = FamilyOf m R → other = classifying) ∧
  (∀ R, PredFamily m site X F R → FinNRep m R → ∀ singleton,
    ∃ k, 2 ≤ k ∧ ∃ classifying,
      NatLaw m site X (PowerP m site F singleton k) classifying ∧ FinNRep m classifying ∧
      ReadPred m site k classifying singleton = R ∧
      ∀ other, NatLaw m site X (PowerP m site F singleton k) other →
        ReadPred m site k other singleton = R → other = classifying)

theorem graded_presheaf_core_of_expanded {A : Type} {m : Membership A}
    (expanded : ExpandedTheory m) : HasGradedPresheafCore m := by
  intro site laws X F G xLaw xRep fRep gRep
  refine ⟨?_, ?_, ?_⟩
  · intro R stable rep
    exact graded_classification expanded.1 expanded.2.1 laws xLaw xRep fRep gRep stable rep
  · intro R natural rep
    exact graded_exponential expanded.1 expanded.2.1 laws xLaw xRep fRep gRep natural rep
  · intro R stable rep singleton
    exact graded_power expanded.1 expanded.2.1 laws xLaw xRep fRep stable rep singleton

theorem expanded_model_with_mrppt_core :
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
      ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasGradedPresheafCore m := by
  obtain ⟨A, inhabitedCarrier, m, expanded, cat, functors⟩ := expanded_model_with_categories
  exact ⟨A, inhabitedCarrier, m, expanded, cat, functors, graded_presheaf_core_of_expanded expanded⟩

end MLEST.MRPPT
