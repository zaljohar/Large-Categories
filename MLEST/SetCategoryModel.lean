import MLEST.ProofSoFar
import MLEST.SetCategory

namespace MLEST.CompositionArithmetic

/-- The countable two-level checkpoint supplies a model carrying the
external category of its level-2 sets and represented functions. -/
theorem exists_countable_level_two_set_category :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B)
      (_ : Countable A) (_ : Countable B) (F : ShiftFrame A B),
      Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧
        FixedContainerComp F.membership ∧
        ∃ C : CategoryTheory.Category (LevelTwoSet F.membership),
          ∀ a b, C.Hom a b = a.Hom b := by
  obtain ⟨A, B, nA, nB, cA, cB, F, ext1, level2, ind, finite, powers, sep⟩ :=
    ProofSoFar.model_exists
  exact ⟨A, B, nA, nB, cA, cB, F, ext1, level2, ind, finite, powers, sep,
    levelTwoSetCategory ext1 level2.ext finite sep, fun _ _ => rfl⟩

end MLEST.CompositionArithmetic
