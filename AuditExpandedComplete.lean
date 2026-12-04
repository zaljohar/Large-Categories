import MLEST.FinalExpandedSoundness

-- These are the actual final targets; no extra structure argument is allowed.
#check MLEST.Reference.FinalExpanded.two_level_exists
#check MLEST.Reference.FinalExpanded.expanded_model_exists
#check MLEST.Reference.FinalExpanded.expanded_model_with_categories
#check MLEST.Reference.FinalExpanded.expanded_reference_consistent
#print axioms MLEST.Reference.FinalExpanded.expanded_model_exists
#print axioms MLEST.Reference.FinalExpanded.expanded_model_with_categories
#print axioms MLEST.Reference.FinalExpanded.expanded_reference_consistent

open MLEST MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded

example : ∃ (A : Type) (_ : Nonempty A) (_ : Countable A)
    (m : Membership A), TwoLevelTheory m :=
  two_level_exists

example : ExpandedModelExists := expanded_model_exists

example : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m :=
  expanded_model_with_categories

example : ExpandedReferenceConsistent := expanded_reference_consistent

#print axioms MLEST.Reference.FinalExpanded.two_level_exists
