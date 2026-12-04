import MLEST.ArithmeticSeedCheckpoint
import MLEST.GroundArithmeticComprehension

/-! Simultaneous ground-arithmetic and categorical checkpoint. Full Z₂ is
proved for the ground reservoirs, NOT asserted of the shifted frame here.
The arithmetic-seed language has not yet been transferred to that frame. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

theorem exists_z2_ground_categorical_diagram :
    ∃ (G : GroundArrayData) (N : StandardNumerals G.seed.m) (D : CountableStageDiagram G),
      (∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R) ∧
      (∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R)) ∧
      Ext D.frame.membership 1 ∧ AtLevel D.frame.membership 2 ∧ IndL1 D.frame.membership ∧
      FirstFiniteSets D.frame.membership ∧ FirstPowersets D.frame.membership ∧
      FixedContainerComp D.frame.membership ∧ HasCompositionTable D.frame.membership ∧
      HasInternalCat D.frame.membership ∧ HasAllInternalFunctorCategories D.frame.membership := by
  obtain ⟨G,N,hN,hZ⟩ := ArithmeticReservoir.exists_ground_arrays_with_z2_reservoirs
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  have e := D.frame_extensional.1
  have l := D.frame_atLevel2
  have f := D.frame_first_finite_sets
  have s := D.frame_fixedComp
  have t := D.frame_hasCompositionTable
  exact ⟨G,N,D,hN,hZ,e,l,D.frame_ind1,f,D.frame_first_powers,s,t,
    internal_cat e l.ext s f t,internal_functor_categories_of_table e l.ext s f t⟩

end MLEST.Reference
