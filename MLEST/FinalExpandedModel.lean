import MLEST.FinalExpandedModelCore
import MLEST.InternalCylinderTripleFiller

noncomputable section
namespace MLEST.Reference.FinalExpanded
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- All higher membership levels, unlimited coded categories and the
internal full second-order arithmetic interpretation hold simultaneously. -/
theorem expanded_model_with_categories : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m := by
  obtain ⟨A,hA,m,T,finite,powers,fixed,table,pa,z2⟩ := expanded_model_exists
  have ext2 := (T.levels 2 le_rfl).ext
  exact ⟨A,hA,m,⟨T,finite,powers,fixed,table,pa,z2⟩,
    internal_cat T.ext1 ext2 fixed finite table,
    internal_functor_categories_of_table T.ext1 ext2 fixed finite table⟩

end MLEST.Reference.FinalExpanded
