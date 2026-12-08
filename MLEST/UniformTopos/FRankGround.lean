import MLEST.HUInfinity.LargeAuxiliaryUniformity
import MLEST.UniformTopos.FProtectedRank
import MLEST.UniformTopos.FShiftSquare
import MLEST.UniformTopos.FWindowTransfer

/-! Ground proofs of the auxiliary bounded-representation and stability
laws. The same hulls are protected at the larger threshold. -/
namespace MLEST.HUInfinity.LargeArrayData

open MLEST.Reference Cardinal
open MLEST.HUInfinity.ER

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ τ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (rank power : I → A)

/-- Add two membership indices for moving rank and power labels. -/
def withRankMarks : Membership G.Node := fun n x y =>
  if n = 14 then ∃ i, x = G.indexNode i ∧ y = G.labelNode (rank i)
  else if n = 15 then ∃ i, x = G.indexNode i ∧ y = G.labelNode (power i)
  else G.auxiliaryMembership n x y

theorem withRankMarks_agrees {n : Nat} (hr : n ≠ 14) (hp : n ≠ 15)
    (x y : G.Node) :
    G.withRankMarks rank power n x y ↔ G.auxiliaryMembership n x y := by
  simp [withRankMarks,hr,hp]

theorem ground_rank_marker :
    AuxValid (G.withRankMarks rank power) rankMarkerLaw := by
  apply (rankMarkerLaw_correct _).mpr
  intro x hx
  obtain ⟨i,rfl⟩ := G.index_view (show G.auxiliaryMembership 1 x x from hx)
  refine ⟨G.labelNode (rank i),?_,?_⟩
  · exact ⟨i,rfl,rfl⟩
  · rintro q ⟨j,hj,rfl⟩
    exact congrArg (G.labelNode ∘ rank) (G.indexNode_inj hj).symm

theorem ground_rank_stage (keep : ∀ i, rank i ∈ (G.stage i).hull) :
    AuxValid (G.withRankMarks rank power) rankStageLaw := by
  apply (rankStageLaw_correct _).mpr
  rintro _ _ ⟨i,rfl,rfl⟩
  exact keep i

theorem ground_rank_chain (ordered : ∀ i k, i < k → m 1 (rank i) (rank k)) :
    AuxValid (G.withRankMarks rank power) rankChainLaw := by
  apply (rankChainLaw_correct _).mpr
  rintro _ _ _ _ h ⟨i,rfl,rfl⟩ ⟨k,rfl,rfl⟩
  exact ordered i k h

theorem ground_protected_reservoir
    (high : I → ClosedStage m κ τ)
    (sameHull : ∀ i, (high i).hull = (G.stage i).hull)
    (small : ∀ i, #{x : A // m 1 x (rank i)} < τ) :
    AuxValid (G.withRankMarks rank power) protectedReservoirLaw := by
  apply (protectedReservoirLaw_correct _).mpr
  rintro _ _ s ⟨i,rfl,rfl⟩ hd hs sub
  obtain ⟨X,hX,rfl⟩ := G.codeNode_at_view i s (show G.auxiliaryMembership 6 (G.indexNode i) s from hs)
  have support : G.labelSet i X ⊆ {x | m 1 x (rank i)} := by
    rintro _ ⟨x,hx,rfl⟩
    exact sub (G.atNode i x) ((G.codeNode_test i X hX x).mpr hx)
  have hd' : rank i ∈ (high i).hull := by
    rw [sameHull]
    exact hd
  obtain ⟨q,Q⟩ := (high i).protected_subset_repr hd' (small i) support
  have hq : q.val ∈ (G.stage i).hull := by
    rw [← sameHull]
    exact q.property
  refine ⟨G.labelNode q.val,hq,?_⟩
  intro y hy
  obtain ⟨a,rfl⟩ := G.atNode_view (show G.auxiliaryMembership 5 (G.indexNode i) y from hy)
  exact (Q a.val).trans ((G.labelSet_mem i X a).trans (G.codeNode_test i X hX a).symm)

theorem ground_protected_power_stable
    (high : I → ClosedStage m κ τ)
    (sameHull : ∀ i, (high i).hull = (G.stage i).hull)
    (small : ∀ i, #{x : A // m 1 x (power i)} < τ) :
    AuxValid (G.withRankMarks rank power) protectedPowerStabilityLaw := by
  apply (protectedPowerStabilityLaw_correct _).mpr
  rintro _ k _ x _ ⟨i,rfl,rfl⟩ hp hx hm
  obtain ⟨j,a,rfl,rfl⟩ := G.stage_view (show G.auxiliaryMembership 5 k x from hx)
  have hp' : power i ∈ (high i).hull := by
    rw [sameHull]
    exact hp
  have ha := (high i).smallMembers (power i) hp' (small i) a.val hm
  change a.val ∈ (G.stage i).hull
  rwa [← sameHull]

end MLEST.HUInfinity.LargeArrayData

#print axioms MLEST.HUInfinity.LargeArrayData.ground_rank_marker
#print axioms MLEST.HUInfinity.LargeArrayData.ground_rank_stage
#print axioms MLEST.HUInfinity.LargeArrayData.ground_rank_chain
#print axioms MLEST.HUInfinity.LargeArrayData.ground_protected_reservoir
#print axioms MLEST.HUInfinity.LargeArrayData.ground_protected_power_stable
