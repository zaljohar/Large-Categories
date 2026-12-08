import MLEST.HUInfinity.LargeReservoirClosure
import MLEST.GroundArithmeticComprehension

/-! Full second-order arithmetic in the constructed large elementary
reservoir. The number domain is standard in the ground model; subset
quantifiers range over its actual reservoir, and elementarity proves
every impredicative comprehension instance. -/
noncomputable section
namespace MLEST.HUInfinity.LargeGroundRows
open MLEST.Reference MLEST.Reference.ArithmeticReservoir
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational
open FirstOrder FirstOrder.Language
variable {κ : Cardinal.{0}}

theorem hull_z2 {X : Type} (m : Membership X) (R : Reservoir m κ)
    (hH : IsHull m R.R) (N : StandardNumerals m) (finite : FirstFiniteSets m)
    (hseed : ArithmeticSeed.seeds N ⊆ R.R) : Z2 (ArithmeticSeed.model N R.R) := by
  classical
  letI : L.Structure (ReservoirDomain X) := structureOf (reservoirMembership (m 1))
  obtain ⟨H,hlabels,hR⟩ := hH
  have hconst : ∀ i, seedConstants N i ∈ H := by
    intro i
    fin_cases i
    · exact (show ArithmeticSeed.numbers N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
    · exact hlabels _
    · exact (show ArithmeticSeed.succGraph N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
    · exact (show ArithmeticSeed.addGraph N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
    · exact (show ArithmeticSeed.mulGraph N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
  have hC := hull_comprehension N H hlabels hconst finite (membership_structure (reservoirMembership (m 1)))
  have he : (∅ : Set X) ∈ R.R := hseed (by simp [ArithmeticSeed.seeds])
  refine ⟨ArithmeticSeed.nonempty N _ he,ArithmeticSeed.base N _,ArithmeticSeed.extensional N _,?_,ArithmeticSeed.induction N _⟩
  rw [hR]
  exact hC

end MLEST.HUInfinity.LargeGroundRows
