import MLEST.HUInfinity.LargeArrayConstruction
import MLEST.HUInfinity.LargeAuxiliary

/-! The large array is fed to the checked Erdős–Rado shift construction.
The partition relation is the only combinatorial input at this boundary;
the auxiliary diagram itself is constructed, rather than assumed. -/
noncomputable section
namespace MLEST.HUInfinity.LargeArrayData
open MLEST.Reference
variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}

/-- Construct the countable shifted diagram of the actual large array,
with arbitrary shared ground names and its countable-fiber fixedness. -/
theorem exists_ER_diagram (G : LargeArrayData I m κ δ)
    (H : ER.SingleER I) (names : Nat → G.Node) :
    Nonempty (ER.CountableDiagram G.auxiliaryMembership names) := by
  exact ER.exists_countable_ER_diagram H G.auxiliaryMembership G.indexNode
    G.indexNode_inj (fun _ => True.intro) (fun _ _ h => h) names

end MLEST.HUInfinity.LargeArrayData
