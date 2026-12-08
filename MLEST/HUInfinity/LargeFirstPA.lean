import MLEST.HUInfinity.LargeAuxiliaryTheory
import MLEST.HUInfinity.ERNamedSyntax
import MLEST.FinalArithmetic

/-! The full first-order arithmetic theory of the concrete ambient model
is reflected into every elementary ground stage, then expressed in the
same auxiliary syntax used by the ER arithmetic readout. -/
noncomputable section
namespace MLEST.HUInfinity.LargeArrayData
open MLEST.Reference MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ)

/-- Reflection of every PA sentence, including the induction scheme. -/
theorem stage_pa_valid (HPA : HasFirstPA m) (i : I) :
    NamedValid (G.first i) Empty.elim paLaws := by
  intro p hp x
  have h := (G.stage i).stage_all_sat (mapFormula (Empty.elim : Empty → G.Stage i) p)
  rw [map_comp] at h
  have he : (Subtype.val : G.Stage i → A) ∘ Empty.elim = (Empty.elim : Empty → A) := by
    funext a; exact a.elim
  rw [he] at h
  exact h.mp (paLaws_valid G.ext1 HPA p hp) x

/-- This is the exact ground first-PA field of ER.ArithmeticLaws. -/
theorem ground_paStage (HPA : HasFirstPA m) (p : MLEST.Formula Empty) (hp : p ∈ paLaws) :
    SchemaValid G.auxiliaryMembership (ER.ArithmeticSyntax.paStage p) := by
  intro ρ w
  change G.auxiliaryMembership 1 (ρ (.inl false)) (ρ (.inl false)) → _
  intro hs
  obtain ⟨i,hi⟩ := G.index_view hs
  change ∀ y, G.auxiliaryMembership 5 (ρ (.inl false)) y → _
  intro y hy
  rw [hi] at hy
  obtain ⟨a,rfl⟩ := G.atNode_view hy
  exact (StageQuery.atStage_correct false p (paLaws_low hp) _ _ (G.atNode i)
    (G.atNode_injective i) Empty.elim ρ (fun p => p.elim)
    (fun y => by rw [hi]; exact G.atNode_guard i y) (G.atNode_mem i)
    (put w 0 (G.atNode i a)) a (by simp [put])).mpr (G.stage_pa_valid HPA i p hp a)

end MLEST.HUInfinity.LargeArrayData
