import MLEST.ArithmeticTransport

/-! The explicit endpoint for the conditional two-level construction.
It is deliberately distinct from `ExpandedModelExists`, which requires
all higher membership levels on the same carrier. -/
namespace MLEST.CompositionArithmetic
universe u
variable {A B N S : Type u}

structure TwoLevelTheory (m : Membership A) : Prop where
  ext1 : Ext m 1
  at2 : AtLevel m 2
  ind1 : IndL1 m
  finite1 : FirstFiniteSets m
  powers1 : FirstPowersets m
  fixedComp : FixedContainerComp m
  table : HasCompositionTable m
  firstPA : HasFirstPA m
  secondArithmetic : HasZ2 m

/-- A single frame satisfies the entire two-level semantic endpoint,
conditional on the precise outstanding auxiliary input. The arithmetic
codes, reservoir and table subset must all belong to this same frame. -/
theorem ShiftFrame.twoLevel_of_auxiliary (F : ShiftFrame A B)
    (hExt : Ext F.firstA 1) (hInd : IndL1 F.firstA)
    (hFinite : FirstFiniteSets F.firstA) (hPowers : FirstPowersets F.firstA)
    (hSep : F.AuxSeparation) (hRes : ReservationLaws F)
    (hInc : InclusionClosure F) (hUC : F.FixedSubsetRep)
    (tableSet : Set B)
    (hTable : ∀ z, F.j z ∈ tableSet ↔
      ∃ f g h, Triple1 F.membership f g h z ∧ Comp2 F.membership f g h)
    (hRange : tableSet ∈ Set.range F.b)
    (firstArith : FirstArithmetic F.membership)
    (hPA : ArithBase firstArith.asModel ∧ Z2Ind firstArith.asModel)
    (arith : InternalArithmetic F.membership) (auxArith : ArithModel N S)
    (e : ArithIso arith.asModel auxArith) (hZ2 : Z2 auxArith) :
    TwoLevelTheory F.membership := by
  have h1 : F.membership 1 = F.firstA 1 := by
    funext x a
    exact propext (F.mem1 x a)
  refine ⟨?_, F.atLevel2_of_auxiliary hExt hSep hRes hInc hUC,
    induction_congr h1 hInd, ?_, ?_, F.fixedComp_of_separation hSep,
    F.table_from_pullback tableSet hTable hRange, ⟨firstArith, hPA⟩,
    hasZ2_of_arithmeticIso arith auxArith e hZ2⟩
  · simpa only [Ext, h1] using hExt
  · simpa only [FirstFiniteSets, Rep, h1] using hFinite
  · simpa only [FirstPowersets, Rep, Sub, h1] using hPowers

end MLEST.CompositionArithmetic
