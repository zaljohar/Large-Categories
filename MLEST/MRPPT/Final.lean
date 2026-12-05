import MLEST.MRPPT.Category
import MLEST.FinalExpandedSoundness

/-! New endpoint on the SAME expanded model. This intentionally names the
proved *core* statements separately from the full planned MRPPT package.
Every category in the quantifier is a frozen CatFields/CatLaws category,
including the particular self-containing Cat2 obtained in the old proof. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded
variable {A : Type}

def HasGradedPresheafCore (m : Membership A) : Prop :=
  ∀ C : CatFields A, CatLaws m C →
  ∀ X F G : PData A, PshLaw m C X → FinPRep m X → FinPRep m F → FinPRep m G →
  (∀ R : R4 A, FamilyLaw m C X F G R → FinRRep m R →
    ∃ k, 2≤k ∧ ∃ q, NatLaw m C X (Stage m C F G k) q ∧ FinNRep m q ∧
      Evaluate m C k q=R ∧ ∀ r, NatLaw m C X (Stage m C F G k) r → Evaluate m C k r=R → r=q) ∧
  (∀ h : NRel A, NatLaw m C (ProdP m X F) G h → FinNRep m h →
    ∃ k, 2≤k ∧ ∃ q, NatLaw m C X (ExpP m C F G k) q ∧ FinNRep m q ∧
      Evaluate m C k q=FamilyOf m h ∧ ∀ r, NatLaw m C X (ExpP m C F G k) r →
        Evaluate m C k r=FamilyOf m h → r=q) ∧
  (∀ S : NRel A, PredFamily m C X F S → FinNRep m S → ∀ e : A,
    ∃ k, 2≤k ∧ ∃ q, NatLaw m C X (PowerP m C F e k) q ∧ FinNRep m q ∧
      ReadPred m C k q e=S ∧ ∀ r, NatLaw m C X (PowerP m C F e k) r → ReadPred m C k r e=S → r=q)

theorem graded_presheaf_core_of_expanded {m : Membership A} (H : ExpandedTheory m) : HasGradedPresheafCore m := by
  intro C L X F G HX hX hF hG
  refine ⟨?_,?_,?_⟩
  · intro R HR hR; exact graded_classification H.1 H.2.1 L HX hX hF hG HR hR
  · intro h hh hr; exact graded_exponential H.1 H.2.1 L HX hX hF hG hh hr
  · intro S HS hS e; exact graded_power H.1 H.2.1 L HX hX hF HS hS e

theorem expanded_model_with_mrppt_core : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧ HasGradedPresheafCore m := by
  obtain ⟨A,hA,m,hE,hC,hF⟩ := expanded_model_with_categories
  exact ⟨A,hA,m,hE,hC,hF,graded_presheaf_core_of_expanded hE⟩

end MLEST.MRPPT
