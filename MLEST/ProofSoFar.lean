import MLEST.AuxiliaryInduction

/-! Consolidated checkpoint, not the expanded consistency endpoint.
The proof below re-exports the actual construction theorem, with its full
statement, rather than assuming a frame or any of its laws. -/
namespace MLEST.ProofSoFar
open MLEST.CompositionArithmetic

/-- One countable, nonempty two-level frame with all original level-2
axioms, first-language induction, finite sets, powersets and fixed-container
comprehension. This is a draft awaiting elaboration and kernel checking. -/
theorem model_exists :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B)
      (_ : Countable A) (_ : Countable B) (F : ShiftFrame A B),
      Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧
        FixedContainerComp F.membership :=
  MLEST.Reference.exists_countable_frame_with_induction

end MLEST.ProofSoFar
