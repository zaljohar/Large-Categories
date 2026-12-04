import MLEST.ShiftTransport

/-! Audit of new definitions and transport lemmas only. There is no new
    unconditional model-existence theorem to audit yet. -/
#check MLEST.CompositionArithmetic.ExpandedModelExists
#check MLEST.CompositionArithmetic.ExactTable
#check MLEST.CompositionArithmetic.FixedContainerComp
#check MLEST.CompositionArithmetic.HasZ2
#check MLEST.CompositionArithmetic.HasFirstPA
#print axioms MLEST.CompositionArithmetic.ShiftFrame.ext2
#print axioms MLEST.CompositionArithmetic.ShiftFrame.uniform_iff_fixed
#print axioms MLEST.CompositionArithmetic.ShiftFrame.rep_from_pullback
#print axioms MLEST.CompositionArithmetic.ShiftFrame.table_from_pullback
#print axioms MLEST.CompositionArithmetic.set_induction_of_Z2
