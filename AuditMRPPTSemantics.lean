import MLEST.MRPPT.Complete
import MLEST.FinalExpandedSoundness

namespace MLEST.MRPPT.SemanticAudit

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded

variable {A : Type} {m : Membership A}

-- 1. The frozen model still yields the original reference consistency theorem.
#eval IO.println "1 frozen base"
#print axioms MLEST.Reference.FinalExpanded.expanded_reference_consistent
#print axioms MLEST.MRPPT.complete_mrppt_of_expanded

-- 2. Splicing under a carrier quantifier has the ordinary satisfaction semantics.
#eval IO.println "2 syntax and coding"
example (p : Formula A) (v : Nat → A) :
    (Formula.ex 1 (MLEST.Reference.NativeInduction.unaryAt p 1)).eval m v ↔
      ∃ a : A, p.sat m a := by
  change (∃ a : A, (MLEST.Reference.NativeInduction.unaryAt p 1).eval m (put v 1 a)) ↔ _
  simp only [splice_eval, Nat.reduceMod, put, ite_true]
#print axioms MLEST.MRPPT.quad_read
#print axioms MLEST.MRPPT.comprehend_unique

-- 3. The site may be the actual self-containing Cat₂ of the same model.
#eval IO.println "3 category and carrier"
example (H : ExpandedTheory m) (hCat : HasInternalCat m) :
    ∃ a C, CatRecord m a C ∧ m 2 a C.objects ∧
      ∃ L : CatLaws m C, FullMRPPTAt ⟨m, C, H.1, H.2.1, L⟩ ∧
        CompletionAt ⟨m, C, H.1, H.2.1, L⟩ := by
  obtain ⟨a, C, hrec, laws, _, _, hself⟩ := hCat
  have h := complete_mrppt_of_expanded H
  exact ⟨a, C, hrec, hself, laws, h.1.2 H.1 H.2.1 C laws, h.2 H.1 H.2.1 C laws⟩
#print axioms MLEST.MRPPT.presheafCategory
#print axioms MLEST.MRPPT.languageCategory

-- 4. The same language supports composition even when witnesses differ.
#eval IO.println "4 finite levels"
example (T : Theory m) (finite : FirstFiniteSets m) {k : Nat}
    (hk : 3 ≤ k) {s t : NRel A} (hs : NDef m k s) (ht : NDef m k t) :
    NRep m k (CompN s t) :=
  ndef_rep T finite hk (ndef_comp finite hk hs ht)
#print axioms MLEST.MRPPT.dependent_cofinal
#print axioms MLEST.MRPPT.stage_rep_mixed

-- 5. These are quotient-level laws and represented stage operations.
#eval IO.println "5 graded universality"
#print axioms MLEST.MRPPT.exp_quotient_hom_square
#print axioms MLEST.MRPPT.power_quotient_subobject_square
#print axioms MLEST.MRPPT.truth_classifier_pullback
#print axioms MLEST.MRPPT.dep_quotient_slice_square
#print axioms MLEST.MRPPT.dependent_common_stage
#print axioms MLEST.MRPPT.dep_quotient_composition

-- 6. Both quantifier adjoints commute with the specified pullback.
#eval IO.println "6 exactness and logic"
#print axioms MLEST.MRPPT.language_coproduct_stable
#print axioms MLEST.MRPPT.language_quotient_universal
#print axioms MLEST.MRPPT.language_surjection_coequalizer
#print axioms MLEST.MRPPT.impPred_adjunction
#print axioms MLEST.MRPPT.existsPred_beckChevalley
#print axioms MLEST.MRPPT.forallPred_beckChevalley

-- 7. Replays must cover the model theorem with the combined specification.
#eval IO.println "7 full model endpoint"
example : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m :=
  expanded_model_with_complete_mrppt
#print axioms MLEST.MRPPT.expanded_model_with_complete_mrppt
#print axioms MLEST.MRPPT.completion_at

end MLEST.MRPPT.SemanticAudit
