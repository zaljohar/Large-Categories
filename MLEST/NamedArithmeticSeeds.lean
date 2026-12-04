import MLEST.NamedArithmeticSeedData
import MLEST.InternalCylinderTripleFiller

noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- Both the categorical construction and the named arithmetic seeds
are retained on one diagram. The ground Z2 assertion is distinguished
from the not-yet-proved shifted Z2 assertion. -/
theorem exists_named_arithmetic_categorical_diagram :
    ∃ (G : GroundArrayData) (N : StandardNumerals G.seed.m)
      (hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R)
      (E : NamedStageDiagram G (G.arithmeticNames N hs)),
      (∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R)) ∧
      Ext E.diagram.frame.membership 1 ∧ AtLevel E.diagram.frame.membership 2 ∧
      IndL1 E.diagram.frame.membership ∧ FirstFiniteSets E.diagram.frame.membership ∧
      FirstPowersets E.diagram.frame.membership ∧ FixedContainerComp E.diagram.frame.membership ∧
      HasCompositionTable E.diagram.frame.membership ∧ HasInternalCat E.diagram.frame.membership ∧
      HasAllInternalFunctorCategories E.diagram.frame.membership ∧
      (∀ a, GroundArrayData.ArithCodeSlot a → E.lowerNamedSet a ∈ Set.range E.diagram.frame.b) ∧
      Nonempty (↥(E.lowerNamedSet 1)) := by
  obtain ⟨G,N,hs,hZ⟩ := ArithmeticReservoir.exists_ground_arrays_with_z2_reservoirs
  obtain ⟨E⟩ := G.exists_named_stage_diagram (G.arithmeticNames N hs) (G.arithmeticNames_stage N hs)
  let D := E.diagram
  have e := D.frame_extensional.1
  have l := D.frame_atLevel2
  have f := D.frame_first_finite_sets
  have s := D.frame_fixedComp
  have t := D.frame_hasCompositionTable
  exact ⟨G,N,hs,E,hZ,e,l,D.frame_ind1,f,D.frame_first_powers,s,t,
    internal_cat e l.ext s f t,internal_functor_categories_of_table e l.ext s f t,
    E.lower_named_represented,⟨E.lowerZero⟩⟩

end MLEST.Reference
