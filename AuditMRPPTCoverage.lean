import MLEST.MRPPT.Final
import MLEST.MRPPT.FiniteCoproducts
import MLEST.MRPPT.Subobjects
import MLEST.MRPPT.SliceFamilies
import MLEST.MRPPT.RegularEpimorphisms
import MLEST.MRPPT.ExponentialColimit
import MLEST.MRPPT.ParameterNaturality

-- These are the implemented declarations in each audit area.
-- The accompanying coverage record lists the obligations still open.

-- 1. Frozen base and foundational dependencies
#print axioms MLEST.Reference.FinalExpanded.expanded_model_with_categories
#print axioms MLEST.MRPPT.expanded_model_with_mrppt_core

-- 2. First-order syntax and exact tuple representations
#print axioms MLEST.MRPPT.comprehend_unique
#print axioms MLEST.MRPPT.defAt_of_rep
#print axioms MLEST.MRPPT.quad_read
#print axioms MLEST.MRPPT.quad_unique

-- 3. Same-carrier presheaves and maps
#print axioms MLEST.MRPPT.presheafCategory
#print axioms MLEST.MRPPT.yoneda_correspondence

-- 4. Global representation and closure
#print axioms MLEST.MRPPT.stage_rep
#print axioms MLEST.MRPPT.classify_rep
#print axioms MLEST.MRPPT.dep_rep
#print axioms MLEST.MRPPT.quot_rep

-- 5. Graded universal properties and transition laws
#print axioms MLEST.MRPPT.gradedExpEquiv
#print axioms MLEST.MRPPT.exp_transition_rep
#print axioms MLEST.MRPPT.exp_eval_coherence
#print axioms MLEST.MRPPT.gradedPowerPredicateEquiv
#print axioms MLEST.MRPPT.power_member_pullback
#print axioms MLEST.MRPPT.truth_map_coherence
#print axioms MLEST.MRPPT.graded_dependent
#print axioms MLEST.MRPPT.dep_transition_rep
#print axioms MLEST.MRPPT.dependent_common_stage
#print axioms MLEST.MRPPT.gradedDepSliceEquiv
#print axioms MLEST.MRPPT.gradedPowerSubobjectEquiv
#print axioms MLEST.MRPPT.gradedTruthSubobjectEquiv
#print axioms MLEST.MRPPT.evaluate_precomposition
#print axioms MLEST.MRPPT.exp_transfer
#print axioms MLEST.MRPPT.eval_substitution
#print axioms MLEST.MRPPT.dep_eval_substitution
#print axioms MLEST.MRPPT.dep_unique

-- 6. Exactness and logic
#print axioms MLEST.MRPPT.one_terminal
#print axioms MLEST.MRPPT.product_universal
#print axioms MLEST.MRPPT.equalizer_universal
#print axioms MLEST.MRPPT.pullback_universal
#print axioms MLEST.MRPPT.zero_initial
#print axioms MLEST.MRPPT.coproduct_universal
#print axioms MLEST.MRPPT.coproduct_disjoint
#print axioms MLEST.MRPPT.mono_iff_pointwise
#print axioms MLEST.MRPPT.image_factorization
#print axioms MLEST.MRPPT.subobjectPredicateEquiv
#print axioms MLEST.MRPPT.quot_kernel
#print axioms MLEST.MRPPT.factor_unique
#print axioms MLEST.MRPPT.existsPred_adjunction
#print axioms MLEST.MRPPT.forallPred_adjunction
#print axioms MLEST.MRPPT.impPred_adjunction
#print axioms MLEST.MRPPT.existsPred_frobenius
#print axioms MLEST.MRPPT.existsPred_beckChevalley
#print axioms MLEST.MRPPT.forallPred_beckChevalley
#print axioms MLEST.MRPPT.pullback_pointwise_surjective
#print axioms MLEST.MRPPT.surjection_coequalizes_kernel_pair

-- 7. Scope of the model endpoint
#print axioms MLEST.Reference.FinalExpanded.expanded_reference_consistent
#print axioms MLEST.MRPPT.graded_presheaf_core_of_expanded
