import MLEST.InternalCylinderTripleFiller
import MLEST.LowerArithmeticTransport
import MLEST.ArithmeticRelationalSyntax

/-! Simultaneous categorical checkpoint on the arithmetic-seeded arrays.
The lower-stage arithmetic schema transfer is not yet proved. In particular,
this theorem does not have HasZ2 or HasFirstPA in its conclusion. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

theorem exists_seeded_categorical_diagram :
    ∃ (G : GroundArrayData) (N : StandardNumerals G.seed.m) (D : CountableStageDiagram G),
      (∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R) ∧
      Ext D.frame.membership 1 ∧ AtLevel D.frame.membership 2 ∧ IndL1 D.frame.membership ∧
      FirstFiniteSets D.frame.membership ∧ FirstPowersets D.frame.membership ∧
      FixedContainerComp D.frame.membership ∧ HasCompositionTable D.frame.membership ∧
      HasInternalCat D.frame.membership ∧ HasAllInternalFunctorCategories D.frame.membership := by
  obtain ⟨G,N,hN⟩ := exists_ground_arithmetic_arrays
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  have e := D.frame_extensional.1
  have l := D.frame_atLevel2
  have f := D.frame_first_finite_sets
  have s := D.frame_fixedComp
  have t := D.frame_hasCompositionTable
  exact ⟨G,N,D,hN,e,l,D.frame_ind1,f,D.frame_first_powers,s,t,
    internal_cat e l.ext s f t,internal_functor_categories_of_table e l.ext s f t⟩

end MLEST.Reference
