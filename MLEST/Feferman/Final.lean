import MLEST.Feferman.InducedCocone
import MLEST.Feferman.Reservoir
import MLEST.Feferman.Tests
import MLEST.MRPPT.Complete

/-! Conditional checkpoint, NOT a strengthened model-existence theorem.
All original category and MRPPT endpoints are inherited on the same carrier.
The concrete Kan-stage endpoint uses the original level-two category fields. -/
namespace MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}

theorem inherited_of_unlimited (H : UnlimitedTheory m) :
    HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧ HasCompleteMRPPT m := by
  obtain ⟨⟨T,finite,powers,fixed,table,pa,z2⟩,fcc,rc⟩ := H
  have ext2 := (T.levels 2 le_rfl).ext
  exact ⟨internal_cat T.ext1 ext2 fixed finite table,
    internal_functor_categories_of_table T.ext1 ext2 fixed finite table,
    complete_mrppt_of_expanded ⟨T,finite,powers,fixed,table,pa,z2⟩⟩

theorem kan_stage_of_unlimited (H : UnlimitedTheory m) {r : Nat} (hr : 2 ≤ r)
    {S B C : CatFields A} {K F : FunFields A} (LB : CatLaws m B)
    (HK : FunOn m S B K)
    (h : ∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) :
    ∃ q o f e, ValidSelection m S B C K F r q ∧
      ExactBin m (r+2) o (LanObj m r q) ∧
      ExactBin m (r+2) f (LanArrow m B C r q) ∧
      ExactBin m (r+2) e (LanUnit m B K r q) ∧
      (∀ b, Ob m B b → ∃! c, LanObj m r q b c) ∧
      (∀ b b' v, Hom m B b b' v → ∃! w, LanArrow m B C r q v w) ∧
      (∀ a, Ob m S a → ∃! v, LanUnit m B K r q a v) := by
  have T := H.1.1
  have finite := H.1.2.1
  obtain ⟨q,Q⟩ := exists_valid_selection T finite hr (H.2.2 (r+1) (by omega)) h
  obtain ⟨⟨o,ho⟩,⟨f,hf⟩,⟨e,he⟩⟩ := lan_graphs T hr B C K q
  exact ⟨q,o,f,e,Q,ho,hf,he,fun b hb => lan_obj_total Q hb,
    fun b b' v hv => lan_arrow_total finite hr (H.2.1 r hr) LB Q hv,
    fun a ha => lan_unit_total LB HK Q ha⟩

end MLEST.Feferman
