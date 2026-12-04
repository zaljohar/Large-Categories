import MLEST.ArithmeticGraphExtractionCore
import MLEST.NamedArithmeticSeeds

noncomputable section

namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- The simultaneous two-level endpoint: no exact-reading hypothesis,
no external Z2 hypothesis, and no cylinder geometry hypothesis. The
separate HasFirstPA and higher-level endpoints are not claimed here. -/
theorem exists_countable_frame_with_categories_and_z2 :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B)
      (_ : Countable A) (_ : Countable B) (F : ShiftFrame A B),
      Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
      FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧
      FixedContainerComp F.membership ∧ HasCompositionTable F.membership ∧
      HasInternalCat F.membership ∧ HasAllInternalFunctorCategories F.membership ∧ HasZ2 F.membership := by
  obtain ⟨G,N,hs,E,hZ,he,hl,hi,hf,hp,hc,ht,hcat,hfun,_,_⟩ :=
    exists_named_arithmetic_categorical_diagram
  let D := E.diagram
  exact ⟨(D).Upper,(D).Lower,(D).nonempty 0,(D).nonempty (-1),(D).stage_countable 0,
    (D).stage_countable (-1),(D).frame,he,hl,hi,hf,hp,hc,ht,hcat,hfun,E.frame_hasZ2 hZ⟩
end MLEST.Reference
