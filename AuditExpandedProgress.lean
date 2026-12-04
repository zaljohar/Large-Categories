import MLEST.TwoLevelCompletion
import MLEST.ReservoirHull
import MLEST.ReservoirMatching
import MLEST.FixedEnumeration
import MLEST.GroundArrays
import MLEST.OrderHullShift
import MLEST.AuxiliaryArrays
import MLEST.AuxiliaryUC
import MLEST.AuxiliarySeparation
import MLEST.AuxiliaryUniformity
import MLEST.AuxiliaryInduction

/-! These are intermediate theorems only. Never use this report as the
semantic-audit or five-lock evidence for ExpandedModelExists. -/
#print axioms MLEST.CompositionArithmetic.ShiftFrame.auxEval_transport
#print axioms MLEST.CompositionArithmetic.ShiftFrame.fixedComp_of_separation
#print axioms MLEST.CompositionArithmetic.ShiftFrame.uniformity_of_reservations
#print axioms MLEST.CompositionArithmetic.ShiftFrame.uc2_of_fixedSubsetRep
#print axioms MLEST.CompositionArithmetic.ShiftFrame.uv2_of_inclusion
#print axioms MLEST.CompositionArithmetic.ShiftFrame.up2_of_inclusion
#print axioms MLEST.CompositionArithmetic.ShiftFrame.pair_transport
#print axioms MLEST.CompositionArithmetic.ShiftFrame.triple_transport
#print axioms MLEST.CompositionArithmetic.ShiftFrame.graph2_transport
#print axioms MLEST.CompositionArithmetic.ShiftFrame.graph3_transport
#print axioms MLEST.CompositionArithmetic.ShiftFrame.atLevel2_of_auxiliary
#print axioms MLEST.CompositionArithmetic.ArithIso.formula_eval
#print axioms MLEST.CompositionArithmetic.ArithIso.comp_of_iso
#print axioms MLEST.CompositionArithmetic.ArithIso.ind_of_iso
#print axioms MLEST.CompositionArithmetic.ArithIso.z2_of_iso
#print axioms MLEST.CompositionArithmetic.standardArithmetic_Z2
#print axioms MLEST.CompositionArithmetic.hasZ2_of_arithmeticIso
#print axioms MLEST.CompositionArithmetic.ShiftFrame.twoLevel_of_auxiliary
#check MLEST.CompositionArithmetic.ExpandedModelExists

#print axioms MLEST.Reference.enlarge_stage_with_copy
#print axioms MLEST.advance_with_agreement
#print axioms MLEST.Reference.map_eval_equiv
#print axioms MLEST.Reference.advance_named
#print axioms MLEST.Reference.named_limit
#print axioms MLEST.Reference.extend_named_theory
#print axioms MLEST.CompositionArithmetic.TwoLevelTheory.complete_named
#print axioms MLEST.CompositionArithmetic.TwoLevelTheory.complete_firstPowers
#print axioms MLEST.CompositionArithmetic.ShiftFrame.mixedComp_correct
#print axioms MLEST.CompositionArithmetic.ShiftFrame.mixedTable_correct
#print axioms MLEST.CompositionArithmetic.ShiftFrame.table_from_mixed_range
#print axioms MLEST.Reference.exists_reservoir_hull
#print axioms MLEST.Reference.reservoir_hull_separation
#print axioms MLEST.ReservoirMatching.build_reserved
#print axioms MLEST.FixedEnumeration.fixed_set_finite

-- New intermediate endpoints. These are not ExpandedModelExists.
#print axioms MLEST.FiniteUniversalSeed.seed_exists
#print axioms MLEST.Reference.enlarge_stage_with_range
#print axioms MLEST.Reference.Copy.finite_extension_stable
#print axioms MLEST.Reference.exists_ground_link
#print axioms MLEST.Reference.groundLink_all_pairs
#print axioms MLEST.Reference.ground_powersets
#print axioms MLEST.Reference.freeSubset_not_def
#print axioms MLEST.Reference.freeSubset_injective
#print axioms MLEST.Reference.GroundReservoir.assign
#print axioms MLEST.CompositionArithmetic.ShiftFrame.groundTable_eq
#print axioms MLEST.Reference.exists_completed_row
#print axioms MLEST.Reference.all_ground_tables_reserved
#print axioms MLEST.Reference.all_ground_hulls
#print axioms MLEST.Reference.exists_ground_composition_arrays
#print axioms MLEST.OrderHull.Presentation.shift_eval
#print axioms MLEST.OrderHull.Presentation.shiftEquiv
#print axioms MLEST.OrderHull.Presentation.shift_moves
#print axioms MLEST.OrderHull.Presentation.shift_constant
#print axioms MLEST.OrderHull.Presentation.shift_preserves_arity

-- Ordered ultrapower and concrete auxiliary array (intermediate only).
#print axioms MLEST.OrderedCylinder.exists_ordered_ultrafilter
#print axioms MLEST.OrderedCylinder.eventually_move
#print axioms MLEST.OrderedCylinder.coordinate_order
#print axioms MLEST.OrderedCylinder.support_tarski_vaught
#print axioms MLEST.OrderedCylinder.translate_formula
#print axioms MLEST.OrderedCylinder.exists_elementary_shift
#print axioms MLEST.Reference.NestedLabels.label_injective
#print axioms MLEST.Reference.exists_groundArrayData
#print axioms MLEST.Reference.GroundArrayData.code_ext
#print axioms MLEST.Reference.GroundArrayData.enum_inj
#print axioms MLEST.Reference.GroundArrayData.exists_auxiliary_shift

-- Concrete countable frame and unrestricted UC2 extraction (intermediate only).
#print axioms MLEST.Reference.shift_hull_closed
#print axioms MLEST.Reference.CountableShiftReduction.sat_iff
#print axioms MLEST.Reference.CountableShiftReduction.all_iff
#print axioms MLEST.Reference.exists_countable_shift_reduction
#print axioms MLEST.Reference.GroundArrayData.exists_countable_auxiliary_shift
#print axioms MLEST.Reference.GroundArrayData.exists_countable_stage_diagram
#print axioms MLEST.Reference.CountableStageDiagram.stageShift
#print axioms MLEST.Reference.CountableStageDiagram.first_ext
#print axioms MLEST.Reference.GroundArrayData.ground_assign_total
#print axioms MLEST.Reference.GroundArrayData.ground_assign_single
#print axioms MLEST.Reference.GroundArrayData.ground_assign_injective
#print axioms MLEST.Reference.GroundArrayData.ground_assign_onto
#print axioms MLEST.Reference.GroundArrayData.ground_assign_reserved
#print axioms MLEST.Reference.CountableStageDiagram.reservoir_represented
#print axioms MLEST.Reference.CountableStageDiagram.frame
#print axioms MLEST.Reference.exists_countable_extensional_frame
#print axioms MLEST.Reference.GroundArrayData.ground_finite_rep
#print axioms MLEST.Reference.GroundArrayData.ground_finite_stable
#print axioms MLEST.Reference.GroundArrayData.ground_enum_total
#print axioms MLEST.Reference.GroundArrayData.ground_enum_injective
#print axioms MLEST.Reference.CountableStageDiagram.fixed_code_finite
#print axioms MLEST.Reference.CountableStageDiagram.fixedSubsetRep
#print axioms MLEST.Reference.CountableStageDiagram.frame_uc2
#print axioms MLEST.Reference.exists_countable_frame_with_uc2

-- Structural transfer and universal closure (intermediate only).
#print axioms MLEST.Reference.Copy.lift_universal
#print axioms MLEST.Reference.Copy.lift_power
#print axioms MLEST.Reference.GroundArrayData.ground_universal_exists
#print axioms MLEST.Reference.GroundArrayData.ground_universal_up
#print axioms MLEST.Reference.GroundArrayData.ground_power_exists
#print axioms MLEST.Reference.GroundArrayData.ground_power_up
#print axioms MLEST.Reference.CountableStageDiagram.inclusionClosure
#print axioms MLEST.Reference.CountableStageDiagram.frame_uv2
#print axioms MLEST.Reference.CountableStageDiagram.frame_up2
#print axioms MLEST.Reference.exists_countable_frame_with_uv_up_uc
#print axioms MLEST.Reference.closeAll_eval
#print axioms MLEST.Reference.auxValid_closeAll
#print axioms MLEST.Reference.CountableStageDiagram.transfer_open
#print axioms MLEST.Reference.GroundArrayData.ground_finite_empty
#print axioms MLEST.Reference.GroundArrayData.ground_finite_insert
#print axioms MLEST.Reference.CountableStageDiagram.stage_finite_code
#print axioms MLEST.Reference.CountableStageDiagram.stage_first_finite_sets
#print axioms MLEST.Reference.CountableStageDiagram.frame_first_finite_sets
#print axioms MLEST.Reference.CountableStageDiagram.frame_first_powers
#print axioms MLEST.Reference.exists_countable_structural_frame

-- Fixed-container separation: intermediate only.
#print axioms MLEST.Reference.abstractFormula_eval
#print axioms MLEST.Reference.schemaValid_abstract
#print axioms MLEST.Reference.CountableStageDiagram.transfer_schema
#print axioms MLEST.Reference.StageQuery.compile_correct
#print axioms MLEST.Reference.StageQuery.unary_correct
#print axioms MLEST.Reference.StageQuery.finite_recode
#print axioms MLEST.Reference.StageQuery.ground_hull_query
#print axioms MLEST.Reference.GroundArrayData.ground_sepLaw
#print axioms MLEST.Reference.CountableStageDiagram.lower_query_separation
#print axioms MLEST.Reference.CountableStageDiagram.frame_auxSeparation
#print axioms MLEST.Reference.CountableStageDiagram.frame_fixedComp
#print axioms MLEST.Reference.CountableStageDiagram.frame_comp2
#print axioms MLEST.Reference.exists_countable_frame_with_fixedComp

-- Adjacent conditional uniformity and L1 induction: intermediate endpoints only.
#print axioms MLEST.Reference.StageQuery.eval_first
#print axioms MLEST.Reference.StageQuery.atStage_correct
#print axioms MLEST.Reference.GroundArrayData.ground_allUpLaw
#print axioms MLEST.Reference.GroundArrayData.ground_matchingLaw
#print axioms MLEST.Reference.CountableStageDiagram.stage_all_up
#print axioms MLEST.Reference.CountableStageDiagram.stage_match
#print axioms MLEST.Reference.CountableStageDiagram.frame_reservations
#print axioms MLEST.Reference.CountableStageDiagram.frame_uniformity2
#print axioms MLEST.Reference.CountableStageDiagram.frame_atLevel2
#print axioms MLEST.Reference.exists_countable_frame_all_level2
#print axioms MLEST.Reference.NativeInduction.rename_correct
#print axioms MLEST.Reference.NativeInduction.indSchema_correct
#print axioms MLEST.Reference.GroundArrayData.ground_inductionLaw
#print axioms MLEST.Reference.CountableStageDiagram.stage_induction
#print axioms MLEST.Reference.CountableStageDiagram.frame_ind1
#print axioms MLEST.Reference.exists_countable_frame_with_induction
