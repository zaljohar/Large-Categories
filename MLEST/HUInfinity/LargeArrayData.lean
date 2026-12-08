import MLEST.HUInfinity.LargeStageChain
import MLEST.HUInfinity.LargeGroundRows

/-!
The concrete large-array interface uses literal substructures of a single
ambient rank model. The construction theorem is in `LargeArrayConstruction`;
the auxiliary presentation and its ground laws use this same data.
-/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal FirstOrder FirstOrder.Language

variable {A : Type} [Nonempty A] {m : Membership A} {κ δ : Cardinal.{0}}

def LargeLink.toCardinalLink {S T : ClosedStage m κ δ} (e : LargeLink S T) :
    LargeGroundRows.CardinalLink (stageMembership S) (stageMembership T) κ where
  copy := e.copy
  freshLabels := e.freshLabels_copy
  fresh := e.fresh_copy

theorem ClosedStage.ext_one (S : ClosedStage m κ δ) (hext : Ext m 1) :
    Ext (stageMembership S) 1 := by
  letI : L.Structure A := structureOf m
  let w : S.hull ⊕ Nat → S.hull := ownVal
  have h := S.hull.subtype.map_formula (extF (P := S.hull) 1) w
  exact (extF_realize 1 w).mp (h.mp ((extF_realize 1 _).mpr hext))

structure LargeArrayData (I : Type) [LinearOrder I] (m : Membership A)
    (κ δ : Cardinal.{0}) where
  index_card : #I = δ
  ext1 : Ext m 1
  stage : I → ClosedStage m κ δ
  link : ∀ i k, i < k → LargeLink (stage i) (stage k)
  reservoir : ∀ i, LargeGroundRows.Reservoir (stageMembership (stage i)) κ
  b : ∀ i k (h : i < k), LargeGroundRows.Assignment
    (link i k h).toCardinalLink (reservoir i)
  tables : ∀ i k (h : i < k),
    (StageTableData.mk (stageMembership (stage k)) (stageMembership (stage i))
      (b i k h).b).mixedTable ∈ (reservoir k).R

end MLEST.HUInfinity
